import Proofs.QuicConnTellARM64LookupNested
import Expected.QuicConnTellARM64LookupImage
import Proofs.QuicConnTellLookupData
import Proofs.QuicConnTellARM64RoomAdmit
import Proofs.QuicConnTellARM64Frame

namespace Quic.ConnTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

structure AtLookup (a : Invocation os) (s : Arm64.State) : Prop where
  frame : Framed a s
  live : s.status = .Running
  pc : s.pc = a.b.child .streamAt
  arena : s.readReg64 (.gpr 27) = a.b.arena
  base : StreamAt.ARM64.tablePtr s = a.b.arena + 928
  slot : StreamAt.ARM64.indexPtr s = scratchAt os.profile a.b 16
  output : StreamAt.ARM64.outputPtr s = scratchAt os.profile a.b 24
  sp : s.sp = childSP os.profile a.b
  link : s.readReg64 (.gpr 30) = continuation (a.calls (lookupSite os.profile))

theorem lookupEntry (e : Loaded l a) : (a.calls (lookupSite os.profile)).actualEntry = a.b.child .streamAt := by
  have h := e.located.child (lookupSite os.profile)
  rw [lookupSiteKind] at h
  exact h.symm

theorem lookupLoadEntry (l : Load os.profile) : (lookupLoad l).actualEntry = l.actualEntry :=
  by cases os <;> rfl

theorem lookupTarget (l : Load os.profile) : continuation l = (lookupLoad l).actualCall + 4 :=
  by cases os <;> rfl

theorem AtLookup.key (k : AtLookup a s) (e : Loaded l a) :
    (StreamAt.ARM64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s =
      lookupKey os.profile a.b a.calls := by
  simp only [StreamAt.ARM64.registered,lookupKey,k.base,k.slot,k.output,k.sp,lookupTarget,
    lookupLoadEntry,lookupEntry e]

theorem AtLookup.image (k : AtLookup a s) (z : LookupImage a) :
    StreamAt.ARM64.HasImage (a.b.child .streamAt) s.mem := by
  apply z.image _ _ (MemoryFrame.perm k.frame)
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtLookup.linked (k : AtLookup a s) (e : Loaded l a) :
    StreamAt.Registered.LinkedCall (lookupOS os).profile (lookupLoad (a.calls (lookupSite os.profile)))
      s.mem.read8 (fun v n => s.mem.canExec v n = true) (scratchAt os.profile a.b 24) (a.b.fp os.profile) := by
  have text := (k.frame.text e).linked
  have bind := e.located.lookupLinked e.link e.incoming.1 e.geometry text
    (exec := fun v n => s.mem.canExec v n = true)
    (fun v n hit => (MemoryFrame.executable k.frame _ _).trans (e.executable v n hit))
  cases os <;> exact bind

theorem AtLookup.input (k : AtLookup a s) (g : Geometry os.profile a.b) {idx : Nat}
    (data : LookupData os.profile a.b (bytes s.mem) idx) :
    StreamAt.ARM64.input s = ⟨word a.b.layout.table,word idx⟩ := by
  have table : (a.b.arena+928).toNat + 8 ≤ 2^64 := subvalid g.state (g.metadata (d := 928) (by decide))
  have index : (scratchAt os.profile a.b 16).toNat + 8 ≤ 2^64 := g.frameFit (inputFit _)
  rw [StreamAt.ARM64.input,k.base,k.slot,read_word _ _ table,read_word _ _ index,data.table,data.index]

theorem AtLookup.apart (k : AtLookup a s) (e : Loaded l a) (z : LookupImage a) :
    ∀ i j, i < 32 → j < 8 →
      (lookupLoad (a.calls (lookupSite os.profile))).actualEntry + BitVec.ofNat 64 i ≠ StreamAt.ARM64.outputPtr s + BitVec.ofNat 64 j := by
  intro i j hi hj
  rw [lookupLoadEntry,lookupEntry e,k.output]
  intro eq
  apply (z.protectedData _ (offset_in z.valid (a := a.b.child .streamAt)
    (w := (lookupCode a.b).size) (by simp [HeapAlloc.Registered.inside,lookupCode]) hi)).2.2
  rw [eq]
  exact offset_in e.geometry.scratch (e.geometry.frameWord (outputFit _) (by decide)) hj

end Quic.ConnTell.ARM64

import Proofs.QuicConnTellX86LookupNested
import Expected.QuicConnTellX86LookupImage
import Proofs.QuicConnTellLookupData
import Proofs.QuicConnTellX86RoomAdmit
import Proofs.QuicConnTellX86Frame

namespace Quic.ConnTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamAt.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

structure AtLookup (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.child .streamAt
  arena : s.regs.r15 = a.b.arena
  base : s.regs.rdi = a.b.arena + 928
  slot : s.regs.rsi = scratchAt os.profile a.b 16
  output : s.regs.rdx = scratchAt os.profile a.b 24
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (lookupSite os.profile))
  df : s.flags.df = false

theorem lookupEntry (e : Loaded l a) : (a.calls (lookupSite os.profile)).actualEntry = a.b.child .streamAt := by
  have h := e.located.child (lookupSite os.profile)
  rw [lookupSiteKind] at h
  exact h.symm

theorem lookupLoadEntry (l : Load os.profile) : (lookupLoad l).actualEntry = l.actualEntry :=
  by cases os <;> rfl

theorem lookupTarget (l : Load os.profile) : continuation l = (lookupLoad l).actualCall + 5 :=
  by cases os <;> rfl

theorem AtLookup.key (k : AtLookup a s) (e : Loaded l a) :
    (StreamAt.X86_64.registered (lookupOS os)).publicKey (lookupLoad (a.calls (lookupSite os.profile))) s =
      lookupKey os.profile a.b a.calls := by
  simp only [StreamAt.X86_64.registered,lookupKey,k.base,k.slot,k.output,k.sp,lookupTarget,
    lookupLoadEntry,lookupEntry e]

theorem AtLookup.image (k : AtLookup a s) (z : LookupImage a) :
    StreamAt.X86_64.memoryImage (a.b.child .streamAt) s.mem = StreamAt.Registered.image (lookupOS os).profile := by
  have eq : StreamAt.Registered.image (lookupOS os).profile = StreamAt.Registered.image os.profile := by cases os <;> rfl
  rw [eq]
  apply z.image _
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtLookup.linked (k : AtLookup a s) (e : Loaded l a) :
    StreamAt.Registered.LinkedCall (lookupOS os).profile (lookupLoad (a.calls (lookupSite os.profile)))
      s.mem.read (fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i)) (scratchAt os.profile a.b 24) (a.b.fp os.profile) := by
  have text := (k.frame.text e).wrapper
  have full : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by cases os <;> exact text
  have bind := e.located.lookupLinked e.link e.incoming.1 e.geometry full
    (exec := fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i))
    (fun _ _ hit i hi => (e.executable _ (offset_in e.geometry.code hit hi)).1)
  cases os <;> exact bind

theorem AtLookup.input (k : AtLookup a s) (g : Geometry os.profile a.b) {idx : Nat}
    (data : LookupData os.profile a.b (bytes s.mem) idx) :
    StreamAt.X86_64.input s = ⟨word a.b.layout.table,word idx⟩ := by
  have table : (a.b.arena+928).toNat + 8 ≤ 2^64 := subvalid g.state (g.metadata (d := 928) (by decide))
  have index : (scratchAt os.profile a.b 16).toNat + 8 ≤ 2^64 := g.frameFit (inputFit _)
  rw [StreamAt.X86_64.input,k.base,k.slot,read_word _ _ table,read_word _ _ index,data.table,data.index]

theorem AtLookup.apart (k : AtLookup a s) (e : Loaded l a) (z : LookupImage a) :
    ∀ i j, i < 24 → j < 8 →
      (lookupLoad (a.calls (lookupSite os.profile))).actualEntry + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j := by
  intro i j hi hj
  rw [lookupLoadEntry,lookupEntry e,k.output]
  intro eq
  apply (z.protectedData _ (offset_in z.valid (a := a.b.child .streamAt)
    (w := (lookupCode a.b).size) (by simp [HeapAlloc.Registered.inside,lookupCode]) hi)).2.2
  rw [eq]
  exact offset_in e.geometry.scratch (e.geometry.frameWord (outputFit _) (by decide)) hj

end Quic.ConnTell.X86_64

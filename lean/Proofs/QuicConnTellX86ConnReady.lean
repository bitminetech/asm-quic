import Proofs.QuicConnTellX86ConnNested
import Expected.QuicConnTellX86ConnImage
import Proofs.QuicConnTellHandleData
import Proofs.QuicConnTellX86RoomAdmit
import Proofs.QuicConnTellX86Frame

namespace Quic.ConnTell.X86_64
variable {closing : Bool}
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

structure AtConn (closing : Bool) (a : Invocation os) (s : Cpu) (out : Address) : Prop where
  frame : Framed a s
  live : s.ms = none
  pc : s.rip = a.b.child .connHandle
  base : s.regs.rdi = a.b.arena
  slot : ConnHandle.X86_64.generationPtr s = a.b.connection
  output : s.regs.rdx = out
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (connSite os.profile closing))
  df : s.flags.df = false
  dst : inside a.b.list out 8
  aligned : out.toNat % 8 = 0

theorem connEntry (e : Loaded l a) : (a.calls (connSite os.profile closing)).actualEntry = a.b.child .connHandle := by
  have h := e.located.child (connSite os.profile closing)
  rw [connSiteKind] at h
  exact h.symm

theorem connLoadEntry (l : Load os.profile) : (connLoad l).actualEntry = l.actualEntry :=
  by cases os <;> rfl

theorem connTarget (l : Load os.profile) : continuation l = (connLoad l).actualCall + 5 :=
  by cases os <;> rfl

theorem AtConn.key (k : AtConn closing a s out) (e : Loaded l a) :
    (ConnHandle.X86_64.registered (connOS os)).publicKey (connLoad (a.calls (connSite os.profile closing))) s =
      connKey os.profile closing a.b a.calls out := by
  simp only [ConnHandle.X86_64.registered,connKey,ConnHandle.X86_64.tablePtr,k.base,k.slot,k.output,k.sp,connTarget,
    connLoadEntry,connEntry (closing := closing) e]

theorem AtConn.image (k : AtConn closing a s out) (z : ConnImage a) :
    ConnHandle.X86_64.memoryImage (a.b.child .connHandle) s.mem = ConnHandle.Registered.image (connOS os).profile := by
  have eq : ConnHandle.Registered.image (connOS os).profile = ConnHandle.Registered.image os.profile := by cases os <;> rfl
  rw [eq]
  apply z.image _
  intro v hit
  have eq := k.frame.outside _ (z.protectedData _ hit)
  exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))

theorem AtConn.linked (k : AtConn closing a s out) (e : Loaded l a) :
    ConnHandle.Registered.LinkedCall (connOS os).profile (connLoad (a.calls (connSite os.profile closing)))
      s.mem.read (fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i)) out := by
  have text := (k.frame.text e).wrapper
  have full : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by cases os <;> exact text
  have bind := e.located.connLinked closing e.link e.incoming.1 e.geometry full
    (exec := fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i))
    (fun _ _ hit i hi => (e.executable _ (offset_in e.geometry.code hit hi)).1) k.dst
  cases os <;> exact bind

theorem AtConn.input (k : AtConn closing a s out) (g : Geometry os.profile a.b) {q : Request}
    (data : HandleData a.b (bytes s.mem) q) :
    ConnHandle.X86_64.input s = ⟨word ConnAt.tableOffset,word a.b.layout.conn,generation (bytes s.mem) a.b.connection⟩ := by
  have gen := Quic.HeapFree.X86_64.le32 s.mem a.b.connection (subvalid g.state g.generationInside)
  have table : (a.b.arena+912).toNat + 8 ≤ 2^64 := subvalid g.state (g.metadata (d := 912) (by decide))
  rw [ConnHandle.X86_64.input,ConnHandle.X86_64.tablePtr,k.base,k.slot,read_word _ _ table,data.connTable,
    generation,gen,BitVec.ofNat_toNat]
  have off : a.b.connection - a.b.arena = word a.b.layout.conn := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  rw [off]

theorem AtConn.apart (k : AtConn closing a s out) (e : Loaded l a) (z : ConnImage a) :
    ∀ i j, i < 40 → j < 8 →
      (connLoad (a.calls (connSite os.profile closing))).actualEntry + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j := by
  intro i j hi hj
  rw [connLoadEntry,connEntry (closing := closing) e,k.output]
  intro eq
  apply (z.protectedData _ (offset_in z.valid (a := a.b.child .connHandle)
    (w := (connCode a.b).size) (by simp [HeapAlloc.Registered.inside,connCode]) hi)).2.1
  rw [eq]
  exact offset_in e.geometry.list k.dst hj

end Quic.ConnTell.X86_64

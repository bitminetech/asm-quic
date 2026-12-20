import Proofs.QuicStreamOutWriterLink
import Expected.QuicStreamOutRISCV64WriterCall
import Proofs.QuicStreamFrameStack
import Proofs.QuicStreamOutRISCV64IndexGrant

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


variable {layout : WriterMap .linuxRV} {job : Transfer}
open Quic.Baseline (Region)

theorem writerPlatform (h : CallFrame a s) {t : RAMMachine}
    (next : StreamFrame.RISCV64.PlatformFrame (writerGuest a layout q job s) t) :
    PlatformFrame a t :=
  ⟨fun r no => (h.regs r no).trans (next.regs r no),
    fun i mem => (h.ram i mem).trans (next.ram i (.inl mem)),h.retains.trans next.retains⟩

theorem writerStore (g : Geometry .linuxRV a.b) (room : q.wire.length ≤ a.b.q.room)
    {v : Address} {n : Nat}
    (hit : StreamFrame.RISCV64.canWrite (writer a.b a.calls layout q job) v n) :
    canWrite a.b v n :=
  ⟨hit.1,hit.2.1,g.writerWrites room (by have := hit.1;omega) hit.2.2⟩

theorem writerProtected (g : Geometry .linuxRV a.b) {v : Address}
    (hit : let b := writer a.b a.calls layout q job
           StreamFrame.Registered.Executable .linuxRV b v ∨ b.state.Contains v ∨
             b.slot.Contains v ∨ b.args.Contains v) :
    writerFoot a (a.physical v).toNat := by
  refine .inr ⟨v,rfl,?_⟩
  rcases hit with x|x|x|x
  · exact .inl x
  · exact .inr (.inl x)
  · exact .inr (.inl (submem g.streamRange x))
  · exact .inr (.inr x)

theorem writerApart (e : Loaded l a) (room : q.wire.length ≤ a.b.q.room)
    (g : StreamFrame.Registered.Geometry .linuxRV (writer a.b a.calls layout q job))
    {v : Address} {n : Nat}
    (hit : StreamFrame.RISCV64.canWrite (writer a.b a.calls layout q job) v n) :
    ∀ i < n, ¬ writerFoot a (a.physical (v+BitVec.ofNat 64 i)).toNat := by
  intro i hi bad
  have perm := writerStore e.geometry room hit
  rcases bad with live|⟨x,eq,hx⟩
  · exact e.writesApart _ _ perm i hi live
  have addr := e.writeInjective v x n perm i hi (BitVec.eq_of_toNat_eq eq.symm)
  subst x
  let w := writer a.b a.calls layout q job
  have clean : StreamFrame.Registered.untouched .linuxRV w (v+BitVec.ofNat 64 i) := by
    rcases hx with code|state|args
    · exact g.codeProtected code
    · exact g.protectedRead (r := w.state) (by simp [w,StreamFrame.Registered.Buffers.inputs]) state
    · exact g.protectedRead (r := w.args) (by simp [w,StreamFrame.Registered.Buffers.inputs]) args
  rcases hit.2.2 with r|r|r|r
  · exact clean.1 (offset_in g.record r hi)
  · exact clean.2.1 (offset_in g.wire r hi)
  · exact clean.2.2.1 (offset_in g.counts r hi)
  · exact clean.2.2.2 (offset_in g.scratch r hi)

end Quic.StreamOut.RISCV64

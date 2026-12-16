import Proofs.QuicRefAckedSeparate
import Expected.QuicRefAckedRISCV64RawChild
import Proofs.QuicRefAckedReclaim
import Proofs.QuicStreamAckedRISCV64
import Proofs.QuicRefAckedRISCV64ChildRun
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}
variable {i : StreamAcked.Registered.Input (bytes a s) (streamArgs a d s)}
variable {eng : StreamAcked.Registered.Engines links (streamArgs a d s)}



theorem Spills.childWrite {m t : Bytes} (h : Spills p s m) (g : Geometry .linuxRV p)
    (w : MemoryFrame (StreamAcked.Registered.mutable .linuxRV (streamBuffers d p)) m t) : Spills p s t := by
  have keep {i : Nat} (fit : i+8 ≤ 112) :
      wordAt t (slot p i) = wordAt m (slot p i) := by
    apply congrArg (BitVec.ofNat 64)
    apply StreamDrop.readLE_agree
    intro j hj
    have area := g.stack_read (stackFit g fit).1
    have endFit := (stackFit g fit).2.2
    have nat : (slot p i+BitVec.ofNat 64 j).toNat = (slot p i).toNat+j := by
      rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [← nat]
    exact w _ (g.slot_clear d (i := i) area fit hj)
  exact ⟨(keep (i := 0) (by decide)).trans h.saved1,
    (keep (i := 8) (by decide)).trans h.saved8,
    (keep (i := 16) (by decide)).trans h.saved9,
    (keep (i := 24) (by decide)).trans h.saved18,
    (keep (i := 32) (by decide)).trans h.saved19,
    (keep (i := 40) (by decide)).trans h.saved20,
    (keep (i := 48) (by decide)).trans h.saved21,
    (keep (i := 56) (by decide)).trans h.saved22,
    (keep (i := 64) (by decide)).trans h.saved23,
    (keep (i := 72) (by decide)).trans h.saved24⟩


theorem StreamStart.after (h : StreamStart a s) (e : Loaded l a)
    (ev : StreamAcked.RISCV64.Returned (streamInvoke a d s i) t) :
    Control a t ∧ AtSite a t (resumeOffset .stream) := by
  have g := e.geometry
  have b := bound_calls e d
  have w : MemoryFrame (StreamAcked.Registered.mutable .linuxRV (streamArgs a d s))
      (bytes a s) (bytes a t) := ev.writes
  rw [h.args e d] at w
  have saved := h.saved.childWrite g w
  have wr := h.writes.trans (w.weaken fun _ hit => g.lift_write hit)
  have pc := ev.pc
  change t.regs.get? .PC = some (streamArgs a d s).ret at pc
  rw [h.args e d] at pc
  change t.regs.get? .PC = some (continuation (d.load .stream)) at pc
  rw [continuation_eq b] at pc
  refine ⟨⟨?_,⟨?_,(fun j hj => (h.fixed.2 j hj).trans (ev.footprint j hj)),h.fixed.retains.trans ev.retains⟩,saved,wr⟩,pc⟩
  · exact (ev.regs .x2 (by unfold StreamAcked.RISCV64.scratchReg;decide)).symm.trans h.sp
  · intro r away
    refine (h.fixed.1 r away).trans (ev.regs r ?_)
    intro hit
    apply away
    simp only [StreamAcked.RISCV64.scratchReg,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold volatileReg <;> decide

end Quic.RefAcked.RISCV64

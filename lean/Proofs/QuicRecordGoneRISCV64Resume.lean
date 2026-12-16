import Proofs.QuicRecordGoneRISCV64Saved
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {i : Nat}

theorem FrameStart.resume {k : Site} {depth len : Nat} (h : FrameStart a k s i)
    (e : Loaded l a) (loan : Loan .linuxRV (buffers a) depth len)
    (w : MemoryFrame (nestedMutable .linuxRV (buffers a) depth) (bytes a s) (bytes a t))
    (pc : t.regs.get? .PC = some (linkPC (buffers a) k))
    (temps : StreamAdvance.RISCV64.Scratch t)
    (regs : ∀ r, ¬ RefAcked.RISCV64.scratchReg r → s.regs.get? r = t.regs.get? r)
    (foot : ∀ j, a.footprint j → s.mem[j]? = t.mem[j]?) (retains : RetainsRAM s t) :
    Cursor a t i (resumeOffset k) := by
  have saved := h.saved.childWrite e.geometry loan w
  have wr := h.writes.trans (w.weaken fun _ hit => loan.lift_write hit)
  have fixed : Fixed a t := by
    refine ⟨?_,(fun j hj => (h.fixed.2 j hj).trans (foot j hj)),h.fixed.retains.trans retains⟩
    intro r away
    refine (h.fixed.1 r away).trans (regs r ?_)
    intro hit
    apply away
    simp only [RefAcked.RISCV64.scratchReg,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold volatileReg <;> decide
  have scratch : Scratch t := by
    intro r hr
    by_cases tmp : r ∈ [.x12,.x13,.x14,.x15,.x16,.x17]
    · exact temps r tmp
    have clear : ¬ RefAcked.RISCV64.scratchReg r := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact False.elim (tmp (by decide)) | unfold RefAcked.RISCV64.scratchReg;decide
    rw [← regs r clear]
    exact h.scratch r hr
  exact ⟨⟨(regs .x2 (by unfold RefAcked.RISCV64.scratchReg;decide)).symm.trans h.sp,fixed,saved,wr⟩,pc,
    (regs .x25 (by unfold RefAcked.RISCV64.scratchReg;decide)).symm.trans h.base,
    (regs .x18 (by unfold RefAcked.RISCV64.scratchReg;decide)).symm.trans h.recPtr,
    (regs .x9 (by unfold RefAcked.RISCV64.scratchReg;decide)).symm.trans h.connPtr,
    (regs .x19 (by unfold RefAcked.RISCV64.scratchReg;decide)).symm.trans h.ack,
    scratch,
    (regs .x23 (by unfold RefAcked.RISCV64.scratchReg;decide)).symm.trans h.cursor,
    (regs .x22 (by unfold RefAcked.RISCV64.scratchReg;decide)).symm.trans h.remaining⟩

theorem FrameStart.afterAck (h : FrameStart a .ack s i) (e : Loaded l a)
    {b : RefAcked.RISCV64.Invocation} (ctx : AckContext a d s b) (ev : RefAcked.RISCV64.Returned b t) :
    Cursor a t i (resumeOffset .ack) := by
  have w := ev.writes
  unfold RefAcked.RISCV64.bytes at w
  rw [ctx.storage,ctx.initial,ctx.physical] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.regs.get? .PC = some (continuation (d.load .ack)) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have foot := ev.footprint
  rw [ctx.initial,ctx.footprint] at foot
  rw [ctx.initial] at regs
  exact h.resume e (ackLoan e.geometry) w pc ev.temps regs foot (ctx.initial ▸ ev.retains)

theorem FrameStart.afterLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    {b : RefLost.RISCV64.Invocation} (ctx : LossContext a d s b) (ev : RefLost.RISCV64.Returned b t) :
    Cursor a t i (resumeOffset .loss) := by
  have w := ev.writes
  unfold RefLost.RISCV64.bytes at w
  rw [ctx.storage,ctx.initial,ctx.physical] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.regs.get? .PC = some (continuation (d.load .loss)) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have foot := ev.footprint
  rw [ctx.initial,ctx.footprint] at foot
  rw [ctx.initial] at regs
  exact h.resume e (lossLoan e.geometry) w pc ev.temps regs foot (ctx.initial ▸ ev.retains)

end Quic.RecordGone.RISCV64
import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossRISCV64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RetireSaved
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

theorem RetireStart.advance (h : RetireStart a s i item) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (lost : retireSlot a.input.x item = true)
    {b : RecordGone.RISCV64.Invocation} (ctx : RetireContext a d s b)
    {z : RecordGone.RISCV64.Deployment (d.load .retire) b} {log} (done : RecordGone.RISCV64.Completed b z log t) :
    Scanning a t (i+1) 446 ∧ log.count ≤ 160 + 6 * (2240 + 2448 * (buffers a).extent) := by
  have bound := done.limit
  rw [ctx.storage] at bound
  refine ⟨?_,bound⟩
  have effect := done.result
  unfold RecordGone.RISCV64.arena RecordGone.RISCV64.input RecordGone.RISCV64.bytes at effect
  rw [ctx.storage,ctx.initial,ctx.physical] at effect
  have next : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) (i+1) (arena a t) :=
    .remove h.progress h.atSlot lost (h.requestBytes e valid d).1 effect
  have lt := (List.getElem?_eq_some_iff.mp h.atSlot).1
  have ev := done.abi
  have w := ev.writes
  unfold RecordGone.RISCV64.bytes at w
  rw [ctx.storage,ctx.initial,ctx.physical] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.regs.get? .PC = some (continuation (d.load .retire)) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have foot := ev.footprint
  rw [ctx.initial,ctx.footprint] at foot
  rw [ctx.initial] at regs
  have loan := retireLoan e.geometry
  obtain ⟨saved,keep⟩ := h.saved.childWrite e.geometry loan w
  have wr := h.writes.trans (w.weaken fun _ hit => loan.lift_write hit)
  have fixed : Fixed a t := by
    refine ⟨?_,(fun j hj => (h.fixed.2 j hj).trans (foot j hj)),h.fixed.retains.trans (ctx.initial ▸ ev.retains)⟩
    intro r away
    refine (h.fixed.1 r away).trans (regs r ?_)
    intro hit
    apply away
    simp only [RecordGone.RISCV64.scratchReg,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold volatileReg <;> decide
  exact ⟨⟨(regs .x2 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.sp,fixed,saved,wr⟩,pc,lt,next,
    (regs .x25 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.base,
    (regs .x18 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.index,
    (regs .x9 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.connPtr,
    ev.scratch,
    (regs .x19 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.ptr,
    (regs .x23 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.number,
    (regs .x20 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.delay,
    (regs .x21 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.cutoff,
    (regs .x24 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.latest,
    (regs .x22 (by unfold RecordGone.RISCV64.scratchReg;decide)).symm.trans h.cursor,
    (keep 160 (by decide)).trans h.first,
    (keep 168 (by decide)).trans h.last,
    (keep 176 (by decide)).trans h.span,
    (keep 144 (by decide)).trans h.history,
    (keep 152 (by decide)).trans h.remaining⟩

end Quic.DetectLoss.Machine.RISCV64

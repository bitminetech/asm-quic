import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossARM64RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RetireSaved
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

theorem RetireStart.advance (h : RetireStart a s i item) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (lost : retireSlot a.input.x item = true)
    {b : RecordGone.ARM64.Invocation os} (ctx : RetireContext a d s b)
    {z : RecordGone.ARM64.Deployment (d.load .retire) b} {log} (done : RecordGone.ARM64.Completed b z log t) :
    Scanning a t (i+1) 536 ∧ log.count ≤ 160 + 6 * (2240 + 2448 * (buffers a).extent) := by
  have bound := done.limit
  rw [ctx.storage] at bound
  refine ⟨?_,bound⟩
  have effect := done.result
  unfold RecordGone.ARM64.arena RecordGone.ARM64.input at effect
  rw [ctx.storage,ctx.initial] at effect
  have next : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) (i+1) (arena a t) :=
    .remove h.progress h.atSlot lost (h.requestBytes e valid d).1 effect
  have lt := (List.getElem?_eq_some_iff.mp h.atSlot).1
  have ev := done.abi
  have w := ev.writes
  rw [ctx.storage,ctx.initial] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.pc = continuation (d.load .retire) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have sp := ev.sp
  have rest := ev.vec
  rw [ctx.initial] at regs sp rest
  have loan := retireLoan e.geometry
  obtain ⟨saved,keep⟩ := h.saved.childWrite e.geometry loan w
  have wr := h.writes.trans (w.weaken fun _ hit => loan.lift_write hit)
  have fixed : Fixed a t := by
    refine ⟨rest.trans h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    exact (regs j hi).trans (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
  exact ⟨⟨ev.live,sp.trans h.sp,fixed,saved,wr⟩,pc,lt,next,
    (regs 27 (by decide)).trans h.base,
    (regs 20 (by decide)).trans h.index,
    (regs 19 (by decide)).trans h.connPtr,
    (regs 21 (by decide)).trans h.ptr,
    (regs 25 (by decide)).trans h.number,
    (regs 22 (by decide)).trans h.delay,
    (regs 23 (by decide)).trans h.cutoff,
    (regs 26 (by decide)).trans h.latest,
    (regs 24 (by decide)).trans h.cursor,
    (keep 144 (by decide)).trans h.first,
    (keep 152 (by decide)).trans h.last,
    (keep 160 (by decide)).trans h.span,
    (keep 128 (by decide)).trans h.history,
    (keep 136 (by decide)).trans h.remaining⟩

end Quic.DetectLoss.Machine.ARM64

import Proofs.QuicDetectLossRetireLink
import Proofs.QuicDetectLossRetireInput
import Expected.QuicDetectLossX86RetireEnv
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RetireSaved
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}


variable {d : Children l}

theorem RetireStart.advance (h : RetireStart a s i item) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (lost : retireSlot a.input.x item = true)
    {b : RecordGone.X86_64.Invocation os} (ctx : RetireContext a d s b)
    {z : RecordGone.X86_64.Deployment (d.load .retire) b} {log} (done : RecordGone.X86_64.Completed b z log t) :
    Scanning a t (i+1) 631 ∧ log.count ≤ 160 + 6 * (2240 + 2448 * (buffers a).extent) := by
  have bound := done.limit
  rw [ctx.storage] at bound
  refine ⟨?_,bound⟩
  have effect := done.result
  unfold RecordGone.X86_64.arena RecordGone.X86_64.input at effect
  rw [ctx.storage,ctx.initial] at effect
  have next : Progress (buffers a).extent a.input.c a.input.x (arena a a.initial) (i+1) (arena a t) :=
    .remove h.progress h.atSlot lost (h.requestBytes e valid d).1 effect
  have lt := (List.getElem?_eq_some_iff.mp h.atSlot).1
  have ev := done.abi
  have w := ev.writes
  rw [ctx.storage,ctx.initial] at w
  have pc := ev.pc
  rw [ctx.storage] at pc
  change t.rip = continuation (d.load .retire) at pc
  rw [continuation_eq (bound_calls e d)] at pc
  have regs := ev.regs
  have sp := ev.sp
  have rest := ev.other
  rw [ctx.initial] at regs sp rest
  have loan := retireLoan e.geometry
  obtain ⟨saved,keep⟩ := h.saved.childWrite e.geometry loan w
  have wr := h.writes.trans (w.weaken fun _ hit => loan.lift_write hit)
  rw [h.sp,BitVec.sub_add_cancel] at sp
  exact ⟨⟨ev.live,sp,rest.trans h.fixed,saved,wr⟩,pc,lt,next,
    (regs .r15 (by unfold HeapFree.X86_64.preserved;decide)).trans h.base,
    (regs .rbp (by unfold HeapFree.X86_64.preserved;decide)).trans h.index,
    (regs .rbx (by unfold HeapFree.X86_64.preserved;decide)).trans h.connPtr,
    (regs .r12 (by unfold HeapFree.X86_64.preserved;decide)).trans h.ptr,
    (keep 16 (by decide)).trans h.number,
    (regs .r13 (by unfold HeapFree.X86_64.preserved;decide)).trans h.delay,
    (keep 0 (by decide)).trans h.cutoff,
    (keep 24 (by decide)).trans h.latest,
    (keep 8 (by decide)).trans h.cursor,
    (keep 80 (by decide)).trans h.first,
    (keep 88 (by decide)).trans h.last,
    (keep 96 (by decide)).trans h.span,
    (keep 64 (by decide)).trans h.history,
    (keep 72 (by decide)).trans h.remaining⟩

end Quic.DetectLoss.Machine.X86_64

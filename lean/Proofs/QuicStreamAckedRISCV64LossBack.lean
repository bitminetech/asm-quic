import Proofs.QuicStreamAckedRISCV64LossInvoke
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data .linuxRV}

variable {call : StreamLoss.RVBody.Call} {es : List RetryEvent}

theorem LossRun.keep (run : LossRun a recov s call es t) (e : Loaded l a)
    (info : LossData a.input recov (bytes a s) r call.g.d)
    : MemoryFrame (borrowed .linuxRV (buffers a)) (bytes a s) (bytes a t) := by
  intro v away
  have give : ∀ i, call.g.d.outside i → mappedBytesView call.g.physical t i = call.g.d.output i :=
    run.execution.result.bytes
  rw [run.physical] at give
  exact (give v.toNat (e.geometry.outside_loss info.layout away)).trans (info.outside e.geometry away)

theorem LossRun.fixed (run : LossRun a recov s call es t) (e : Loaded l a)
    (h : Retrying a s r) : Fixed a t := by
  have abi : StreamLoss.RVBody.ABI call t := run.execution.abi
  obtain ⟨_,regs,retains⟩ := abi
  rw [run.entry] at regs retains
  have frame : StreamLoss.RVBody.Frame call t := run.execution.frame
  unfold StreamLoss.RVBody.Frame at frame
  rw [run.entry,run.physical,run.layout] at frame
  refine ⟨fun j hj => (h.fixed.1 j hj).trans (regs j ?_).symm,
    (fun i hi => (h.fixed.2 i hi).trans (frame i ?_).symm),h.fixed.retains.trans retains⟩
  · intro bad
    apply hj
    simp only [StreamLoss.RVBody.scratch,List.mem_cons,List.not_mem_nil,or_false] at bad
    rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [volatileReg]
  · intro v hit eq
    have m : mutable .linuxRV (buffers a) v := by
      rcases hit with ram|stk
      · exact .inl (e.geometry.loss_ram a.input.slot_fit ram)
      · exact .inr (e.geometry.loss_frame_in (s := lossOffset a) stk)
    have fit : canWrite (buffers a) v 1 := ⟨.inl rfl,Nat.mod_one _,m⟩
    have no := e.writesApart v 1 fit 0 (by decide)
    rw [eq] at hi
    apply no
    simpa using hi

theorem Retrying.back (h : Retrying a s r) (e : Loaded l a)
    (run : LossRun a recov s call es t)
    (info : LossData a.input recov (bytes a s) r call.g.d) :
    Control a t ∧ Located a t (resumeOffset .retry) := by
  have w := run.keep e info
  have saved := h.saved.borrow e.geometry w
  have writes := h.writes.trans (w.weaken (borrowed_in _ _))
  have ab : StreamLoss.RVBody.ABI call t := run.execution.abi
  obtain ⟨pc,regs,_⟩ := ab
  rw [run.entry] at regs
  rw [run.layout] at pc
  have ret : (lossBuffers a).ret = linkPC (buffers a) .retry := by rfl
  have sp : HasWord t 2 (frame (buffers a)) := by
    change t.regs.get? .x2 = _
    rw [regs .x2 (by simp [StreamLoss.RVBody.scratch])]
    exact h.sp
  exact ⟨⟨sp,run.fixed e h,saved,writes⟩,pc.trans (congrArg some ret)⟩

end Quic.StreamAcked.RISCV64

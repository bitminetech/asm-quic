import Proofs.QuicStreamAckedX86LossInvoke
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {recov : Recovery d (buffers a) (lossOffset a)} {c : StreamLoss.Registered.Data os.profile}

variable {call : StreamLoss.X86_64.Call (platform os)} {es : List RetryEvent}

theorem LossRun.keep (run : LossRun a recov s call es t) (e : Loaded l a)
    : MemoryFrame (borrowed os.profile (buffers a)) s.mem t.mem := by
  have frame : StreamLoss.X86_64.Frame call t := run.execution.frame
  unfold StreamLoss.X86_64.Frame at frame
  rw [run.entry,run.layout] at frame
  have eq : StreamLoss.X86_64.frame (lossBuffers a) = (lossBuffers a).frame os.profile := by
    cases os <;> rfl
  rw [eq] at frame
  intro v away
  exact frame v (fun hit => away (.inl (e.geometry.loss_ram a.input.slot_fit hit)))
    (fun hit => away (e.geometry.borrow_loss hit))

theorem Retrying.back (h : Retrying a s r) (e : Loaded l a)
    (run : LossRun a recov s call es t) :
    Control a t ∧ Located a t (resumeOffset .retry) := by
  have w := run.keep e
  have saved := h.saved.borrow e.geometry w
  have writes := h.writes.trans (w.weaken (borrowed_in _ _))
  have ab : StreamLoss.X86_64.ABI call t := run.execution.abi
  unfold StreamLoss.X86_64.ABI at ab
  rw [run.entry,run.layout] at ab
  have ret : (lossBuffers a).ret = linkPC (buffers a) .retry := by cases os <;> rfl
  have keep := ab.2.2.2.2
  have sp : t.regs.rsp = frame (buffers a) := by
    rw [ab.2.2.1,h.sp];bv_omega
  have fixed : Fixed a t :=
    ⟨ab.2.2.2.1.trans h.fixed.1,(keep .r14 (by simp [Quic.HeapAlloc.X86_64.preserved])).trans h.fixed.2.1,
      (keep .r15 (by simp [Quic.HeapAlloc.X86_64.preserved])).trans h.fixed.2.2⟩
  exact ⟨⟨ab.1,sp,fixed,saved,writes⟩,ab.2.1.trans ret⟩

end Quic.StreamAcked.X86_64

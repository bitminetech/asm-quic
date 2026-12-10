import Expected.QuicVgetX86_64Baseline
import Proofs.QuicVgetX86_64
import Proofs.QuicPut24Contract

namespace Quic.Vget.X86_64

open Quic.Put24.Contract Registered
open X86

private theorem publicDuration : PublicDuration := by
  intro b₁ b₂ s₁ s₂ e₁ e₂ base wire count out stack link available width retireCost eventCost
  rw [public_trace b₁ b₂ s₁ s₂ e₁ e₂ base wire count out stack link available width]

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  have core : Baseline.Equal equalRequirements := equal
  have rollback : Executions os fun _ s t =>
      ¬ Enough (available s) (selectedWidth s) → t.mem = s.mem := by
    intro load s t entered fetched returned memory short
    rw [memory]
    unfold referenceMemory
    rw [(reference_cases (available s) (s.mem.read) (input s) _ _).2]
    exact if_neg short
  refine { core with
    sufficientCapacity := ?_
    rollback := rollback
    commitPropagation := rollback
    timingModel := publicDuration
    otherTimingClaims := publicDuration
    callingConvention := ⟨direct_target_after_slide _, core.callingConvention, ?_⟩ }
  · intro load s t entered fetched returned memory
    rw [congrArg X86.Regs.rax returned.2.2.2]
    rw [(reference_cases (available s) (s.mem.read) (input s) Unit.unit (fun _ _ => Unit.unit)).1]
    rfl
  · intro load s t entered fetched returned memory
    rw [returned.1, entered.returnAddress]

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Vget.X86_64

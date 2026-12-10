import Expected.QuicVgetRISCV64Baseline
import Proofs.QuicVgetRISCV64
import Proofs.QuicPut24Contract

namespace Quic.Vget.RISCV64

open Quic.Put24.Contract Registered
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem publicDuration : PublicDuration := by
  intro a b ea eb base wire count out link available width retireCost eventCost
  rw [public_trace a b ea eb base wire count out link available width]

private theorem baseline (os : OS) : Baseline.Equal (requirementsFor os) := by
  have core : Baseline.Equal equalRequirements := equal
  have rollback : Executions os fun _ c t =>
      ¬ Enough (available c) (selectedWidth c) → t.mem = c.initial.mem := by
    intro load c t entered fetched returned memory short
    rw [memory]
    unfold referenceMemory
    rw [(reference_cases (available c) (readByte c) (c.input) _ _).2]
    exact if_neg short
  refine { core with
    sufficientCapacity := ?_
    rollback := rollback
    commitPropagation := rollback
    timingModel := publicDuration
    otherTimingClaims := publicDuration
    callingConvention := ⟨direct_target_after_slide _, core.callingConvention, ?_⟩ }
  · intro load c t entered fetched returned memory
    rw [returned.2.1]
    rw [(reference_cases (available c) (readByte c) (c.input) Unit.unit (fun _ _ => Unit.unit)).1]
    rfl
  · intro load c t entered fetched returned memory
    rw [returned.1, entered.returnAddress]

theorem linux_equal : LinuxExpected := baseline .linux

end Quic.Vget.RISCV64

import Expected.QuicPTOPeriodUncappedRISCV64Baseline
import Proofs.QuicPTOPeriodUncappedBaseline
import Proofs.QuicPTOPeriodUncappedRISCV64Equal

namespace Quic.PTOPeriodUncapped.RISCV64

open Registered Quic.RISCV64.LinuxRAM

theorem linux_baseline_equal : LinuxBaseline := by
  refine Registered.baseline model ?_ ?_ ?_ ?_ ?_ ?_
  · intro load s t entered fetched memory returned
    exact congrArg (fun word : Option Word => word.getD 0) returned.2.1
  · intro load s t entered fetched memory returned failure
    change (fun m : RAMMachine => t.machine.mem = m.mem) = fun m : RAMMachine => s.machine.mem = m.mem
    change (fun m : RAMMachine => t.machine.mem = m.mem) = fun m : RAMMachine => storeReference s.context s.out = m.mem at memory
    change (t.machine.regs.get? LeanRV64D.Register.x10).getD 0 ≠ 0 at failure
    rw [returned.2.1] at failure
    have none := result_none (inputs s.context.toContext) failure
    rw [memory]
    unfold storeReference
    rw [none]
    rw [entered.1]
  · intro s t same
    exact public_trace s.context t.context (congrArg Public.values same)
      (congrArg Public.load same) (congrArg (fun k => k.args.conn) same)
      (congrArg (fun k => k.args.space) same) (congrArg (fun k => k.args.out) same)
  · intro s e member
    exact Or.inl (trace_access s.context e member)
  · intro load s t entered fetched memory returned
    exact (congrArg (fun word : Option Word => word.getD 0) returned.1).trans entered.2.2.1
  · intro load s entered
    obtain ⟨t, fetched, memory, returned, bound⟩ := equal s.context s.out
    refine ⟨⟨s.context, s.out, t⟩, ?_, ?_, returned, bound⟩
    · simpa only [model, entered.1] using fetched
    · change (fun m : RAMMachine => t.mem = m.mem) = fun m : RAMMachine => storeReference s.context s.out = m.mem
      rw [memory]

end Quic.PTOPeriodUncapped.RISCV64

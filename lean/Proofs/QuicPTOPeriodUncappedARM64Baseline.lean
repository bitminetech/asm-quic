import Expected.QuicPTOPeriodUncappedARM64Baseline
import Proofs.QuicPTOPeriodUncappedBaseline
import Proofs.QuicPTOPeriodUncappedARM64Equal

namespace Quic.PTOPeriodUncapped.ARM64

open Arm64 Registered

private theorem fullBaseline (os : OS) :
    Quic.Baseline.Equal (requirements os.profile (model os)) := by
  refine Registered.baseline (model os) ?_ ?_ ?_ ?_ ?_ ?_
  · intro load s t entered fetched memory returned
    exact returned.2.2.2.1
  · intro load s t entered fetched memory returned failure
    change t.mem = s.mem
    change t.mem = referenceMemory s at memory
    rw [memory]
    unfold referenceMemory
    exact congrArg (fun v => match v with | some v => s.mem.write64 (ptr s 2) v | none => s.mem)
      (result_none (inputs s) (returned.2.2.2.1 ▸ failure))
  · intro s t same
    exact public_trace s.pc s t (congrArg Public.values same)
      (congrArg (fun k => k.args.conn) same) (congrArg (fun k => k.args.space) same)
      (congrArg (fun k => k.args.out) same) |>.trans
        (congrArg (fun pc => fullTrace pc t) (congrArg Public.load same))
  · intro s e member
    exact Or.inl (trace_access s.pc s e member)
  · intro load s t entered fetched memory returned
    exact returned.1.trans entered.2.1
  · intro load s entered
    obtain ⟨t, fetched, memory, returned, bound⟩ := equal load.base s entered.1
    rw [← entered.1.pc] at fetched bound
    exact ⟨t, fetched, memory, returned, by cases os <;> exact bound⟩

theorem linux_baseline_equal : LinuxBaseline := fullBaseline .linux
theorem macos_baseline_equal : MacosBaseline := fullBaseline .macos
theorem windows_baseline_equal : WindowsBaseline := fullBaseline .windows

end Quic.PTOPeriodUncapped.ARM64

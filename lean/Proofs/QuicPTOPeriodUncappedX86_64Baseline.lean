import Expected.QuicPTOPeriodUncappedX86_64Baseline
import Proofs.QuicPTOPeriodUncappedBaseline
import Proofs.QuicPTOPeriodUncappedX86_64Equal

namespace Quic.PTOPeriodUncapped.X86_64

open X86 Registered

private theorem fullBaseline (os : OS) :
    Quic.Baseline.Equal (requirements os.profile (model os)) := by
  refine Registered.baseline (model os) ?_ ?_ ?_ ?_ ?_ ?_
  · intro load s t entered fetched memory returned
    exact returned.1
  · intro load s t entered fetched memory returned failure
    change t.mem = s.mem
    change t.mem = referenceMemory s at memory
    rw [memory]
    unfold referenceMemory
    exact congrArg (fun v => match v with | some v => s.mem.writeSize .q s.regs.rdx v | none => s.mem)
      (result_none (inputs s) (returned.1 ▸ failure))
  · intro s t same
    have stack : s.regs.rsp = t.regs.rsp :=
      Option.some.inj (congrArg Public.returnAddressSlot same)
    exact public_trace s.rip s t (congrArg Public.values same)
      (congrArg (fun k => k.args.conn) same) (congrArg (fun k => k.args.space) same)
      (congrArg (fun k => k.args.out) same) stack |>.trans
        (congrArg (fun pc => fullTrace pc t) (congrArg Public.load same))
  · intro s e member
    rcases trace_access s.rip s e member with access | stack
    · exact Or.inl access
    · exact Or.inr ⟨s.regs.rsp, rfl, stack⟩
  · intro load s t entered fetched memory returned
    exact returned.2.2.1.trans entered.2.1
  · intro load s entered
    obtain ⟨r, w, x, abi, io⟩ := entered.1
    obtain ⟨t, fetched, memory, returned, bound⟩ := equal load.base s r w x abi io
    rw [← abi.ip] at fetched bound
    exact ⟨t, fetched, memory, returned, by cases os <;> exact bound⟩

theorem linux_baseline_equal : LinuxBaseline := fullBaseline .linux
theorem macos_baseline_equal : MacosBaseline := fullBaseline .macos
theorem windows_baseline_equal : WindowsBaseline := fullBaseline .windows

end Quic.PTOPeriodUncapped.X86_64

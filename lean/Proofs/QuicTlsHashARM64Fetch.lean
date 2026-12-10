import Proofs.QuicTlsHashARM64Observed
import Models.QuicTlsHashARM64
import Proofs.QuicTlsHashARM64Call
namespace Quic.TlsHash.ARM64
open Arm64
theorem call_observed (base delta : BitVec 64) (s : State) (running : s.status = .Running)
    (pc : s.pc = base + 28) (image : CallImage base delta s.mem) :
    ObservedReplay (program base) s (callTrace base delta) (relocatedCall base delta s) := by
  let p := program base
  let a := p.evalInst (.addSubImm .W64 .ADD .x1 .x0 616 false) s
  let b := p.evalInst (.addSubImm .W64 .ADD .x0 .x0 704 false) a
  have astep : ObservedStep p s (observe (.addSubImm .W64 .ADD .x1 .x0 616 false) s a) a := by
    apply ObservedStep.exec running ?_ rfl
    rw [pc]
    exact image.first
  have aready : a.status = .Running ∧ a.pc = base + 32 ∧ a.mem = s.mem := by
    simp [a, p, call_first, State.advancePC, State.writeReg64, pc, BitVec.add_assoc, running]
  have bstep : ObservedStep p a (observe (.addSubImm .W64 .ADD .x0 .x0 704 false) a b) b := by
    apply ObservedStep.exec aready.1 ?_ rfl
    rw [aready.2.1, aready.2.2]
    exact image.second
  have bready : b.status = .Running ∧ b.pc = base + 36 ∧ b.mem = s.mem := by
    simp [b, p, call_second, State.advancePC, State.writeReg64, aready.1, aready.2.1, aready.2.2, BitVec.add_assoc]
  have cstep : ObservedStep p b (observe (.bl delta) b (p.evalInst (.bl delta) b)) (p.evalInst (.bl delta) b) := by
    apply ObservedStep.exec bready.1 ?_ rfl
    rw [bready.2.1, bready.2.2]
    exact image.branch
  have astepObs : observe (.addSubImm .W64 .ADD .x1 .x0 616 false) s a = ⟨base + 28, base + 32, none⟩ := by
    change (⟨s.pc, a.pc, none⟩ : Observation) = _
    rw [pc, aready.2.1]
  have bstepObs : observe (.addSubImm .W64 .ADD .x0 .x0 704 false) a b = ⟨base + 32, base + 36, none⟩ := by
    change (⟨a.pc, b.pc, none⟩ : Observation) = _
    rw [aready.2.1, bready.2.1]
  have cstepObs : observe (.bl delta) b (p.evalInst (.bl delta) b) = ⟨base + 36, base + 36 + delta, none⟩ := by
    change (⟨b.pc, b.pc + delta, none⟩ : Observation) = _
    rw [bready.2.1]
  exact ObservedReplay.step (astepObs ▸ astep) (ObservedReplay.step (bstepObs ▸ bstep) (ObservedReplay.step (cstepObs ▸ cstep) (ObservedReplay.done _)))
theorem call_steps (base delta : BitVec 64) (s : State) (running : s.status = .Running)
    (pc : s.pc = base + 28) (image : CallImage base delta s.mem) :
    Steps (program base) s (relocatedCall base delta s) :=
  observed_steps (call_observed base delta s running pc image)
end Quic.TlsHash.ARM64

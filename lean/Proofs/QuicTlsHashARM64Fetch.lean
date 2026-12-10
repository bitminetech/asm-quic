import Models.QuicTlsHashARM64
import Proofs.QuicTlsHashARM64Call
namespace Quic.TlsHash.ARM64
open Arm64
theorem call_steps (base delta : BitVec 64) (s : State) (running : s.status = .Running)
    (pc : s.pc = base + 28) (image : CallImage base delta s.mem) :
    Steps (program base) s (relocatedCall base delta s) := by
  let p := program base
  let a := p.evalInst (.addSubImm .W64 .ADD .x1 .x0 616 false) s
  let b := p.evalInst (.addSubImm .W64 .ADD .x0 .x0 704 false) a
  have astep : Step p s a := by
    apply Step.exec running
    rw [pc]
    exact image.first
  have aready : a.status = .Running ∧ a.pc = base + 32 ∧ a.mem = s.mem := by
    simp [a, p, call_first, State.advancePC, State.writeReg64, pc, BitVec.add_assoc, running]
  have bstep : Step p a b := by
    apply Step.exec aready.1
    rw [aready.2.1, aready.2.2]
    exact image.second
  have bready : b.status = .Running ∧ b.pc = base + 36 ∧ b.mem = s.mem := by
    simp [b, p, call_second, State.advancePC, State.writeReg64, aready.1, aready.2.1, aready.2.2, BitVec.add_assoc]
  have cstep : Step p b (p.evalInst (.bl delta) b) := by
    apply Step.exec bready.1
    rw [bready.2.1, bready.2.2]
    exact image.branch
  exact Steps.step astep (Steps.step bstep (Steps.step cstep (Steps.refl _)))
end Quic.TlsHash.ARM64

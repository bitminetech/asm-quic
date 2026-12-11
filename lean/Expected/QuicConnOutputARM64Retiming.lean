import Arm64.Trusted.ISA.Semantics

namespace Quic.ConnOutput.ARM64

open Arm64

abbrev Word := BitVec 64

def reg (s : State) (n : BitVec 5) : Word := s.readReg64 (.gpr n)

/-- Executable placement supplies the three words from the timer-call path.
The theorem stops at the timer entry with its two borrowed argument pointers. -/
def RetimingExpected (setup0 setup1 call : BitVec 32) (targetDelta : Word) : Prop :=
  ∀ (base : Word) (s : State),
    s.status = .Running → s.pc = base →
    (∀ site : Fin 3,
      let address := base + BitVec.ofNat 64 (4 * site.val)
      address.toNat % 4 = 0 ∧ s.mem.canExec address 4 = true ∧
      s.mem.read32 address = [setup0, setup1, call][site.val]!) →
    let program := Program.ofWords base [setup0, setup1, call]
    ∃ i0 i1 i2 a b t,
      program.fetchMem s.mem s.pc = some i0 ∧
      a = program.evalInst i0 s ∧ a.status = .Running ∧ a.pc = base + 4 ∧
      program.fetchMem a.mem a.pc = some i1 ∧
      b = program.evalInst i1 a ∧ b.status = .Running ∧ b.pc = base + 8 ∧
      program.fetchMem b.mem b.pc = some i2 ∧
      t = program.evalInst i2 b ∧ t.status = .Running ∧ t.pc = base + 8 + targetDelta ∧
      t.sp = s.sp ∧ t.mem = s.mem ∧
      reg t 0 = reg s 19 ∧ reg t 1 = reg s 27 + 208 ∧ reg t 30 = base + 12

end Quic.ConnOutput.ARM64

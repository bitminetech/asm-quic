import Expected.QuicConnNewHistoryARM64

namespace Quic.ConnNew.ARM64

open Arm64

def siteAddress (entry : Address) (i : Nat) : Address :=
  entry + BitVec.ofNat 64 (4 * i)

def pairMemory (s : State) : Memory :=
  let address := descriptorAddress s
  (s.mem.write64 address 0).write64 (address + 8) 0

/-- The first four instructions read the incoming code image. The fifth
    reads the word at its own address after the pair store. -/
def CodeAtDescriptor (entry : Address) (s : State) : Prop :=
  ∀ i : Fin descriptorWords.length,
    let pc := siteAddress entry i.val
    let memory := if i.val = 4 then pairMemory s else s.mem
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = descriptorWords[i.val]

inductive DescriptorSteps (program : Program) : Nat → State → State → Prop where
  | done (s : State) : DescriptorSteps program 0 s s
  | next {n : Nat} {s t u : State} (first : Step program s t)
      (tail : DescriptorSteps program n t u) : DescriptorSteps program (n + 1) s u

def FetchedExpected : Prop :=
  ∀ (entry : Address) (s : State),
    s.pc = entry → s.status = .Running → CodeAtDescriptor entry s →
    s.mem.canRead (memoryInput s) 8 = true →
    s.mem.canWrite (descriptorAddress s) 16 = true →
    (pairMemory s).canWrite (descriptorAddress s + 16) 8 = true →
    DescriptorSteps (descriptorProgram entry) 5 s (descriptorResult s)

end Quic.ConnNew.ARM64

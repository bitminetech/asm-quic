import Arm64.Trusted.ISA.Semantics

namespace Quic.ConnNew.ARM64

open Arm64

abbrev Address := BitVec 64

/-- The five instructions after C_SENT_CAP is stored and before the TLS
    allocation is prepared. Identical on the three linked ARM64 profiles. -/
def descriptorWords : List (BitVec 32) :=
  [0xf9444a69, 0x8b090369, 0x8b001d29, 0xa9007d3f, 0xf900093f]

def descriptorInstructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 0x890),
   .addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 9) .LSL 0,
   .addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 0) .LSL 7,
   .stp .W64 .xzr .xzr (.Offset (.gpr 9) 0),
   .str .X64 .xzr (.Offset (.gpr 9) 16)]

def descriptorProgram (entry : Address) : Program :=
  Program.ofWords entry descriptorWords

def memoryInput (s : State) : Address := s.readReg64 (.gpr 19) + 0x890

def descriptorAddress (s : State) : Address :=
  s.readReg64 (.gpr 27) + s.mem.read64 (memoryInput s) + (s.readReg64 (.gpr 0) <<< 7)

def descriptorResult (s : State) : State :=
  let address := descriptorAddress s
  let memory := ((s.mem.write64 address 0).write64 (address + 8) 0).write64 (address + 16) 0
  ((s.writeReg64 (.gpr 9) address).setMem memory).setPC (s.pc + 20)

def DecodeExpected : Prop :=
  descriptorWords.map decode = descriptorInstructions.map some

def MemoryExpected : Prop :=
  ∀ entry (s : State),
    s.mem.canRead (memoryInput s) 8 = true →
    s.mem.canWrite (descriptorAddress s) 16 = true →
    ((s.mem.write64 (descriptorAddress s) 0).write64
      (descriptorAddress s + 8) 0).canWrite (descriptorAddress s + 16) 8 = true →
    descriptorInstructions.foldl
      (fun state instr => (descriptorProgram entry).evalInst instr state) s = descriptorResult s

end Quic.ConnNew.ARM64

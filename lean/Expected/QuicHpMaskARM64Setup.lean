import Expected.QuicHpMaskARM64Call

namespace Quic.HpMask.ARM64
open Arm64

def setupInstructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .addSubImm .W64 .SUB .sp .sp 96 false,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x2 .LSL 0,
   .ldr .W64 .X64 false (.gpr 9) (.Offset .x1 0),
   .ldr .W64 .X64 false (.gpr 10) (.Offset .x1 8),
   .stp .W64 (.gpr 9) (.gpr 10) (.Offset .sp 80),
   .moveWide .W64 .MOVZ (.gpr 10) 16 0,
   .str .X64 (.gpr 10) (.Offset .sp 16),
   .moveWide .W64 .MOVZ (.gpr 17) 40 0,
   .moveWide .W64 .MOVK (.gpr 17) 0 16,
   .moveWide .W64 .MOVK (.gpr 17) 0 32,
   .moveWide .W64 .MOVK (.gpr 17) 0 48,
   .str .X64 (.gpr 17) (.Offset .sp 0),
   .moveWide .W64 .MOVZ (.gpr 17) 24 0,
   .str .X64 (.gpr 17) (.Offset .sp 8),
   .stp .W64 .xzr .xzr (.Offset .sp 24),
   .moveWide .W64 .MOVZ (.gpr 9) 40 0,
   .str .X64 (.gpr 9) (.Offset .sp 40),
   .addSubImm .W64 .ADD .x1 .sp 80 false,
   .addSubImm .W64 .ADD .x2 .sp 0 false,
   .addSubImm .W64 .ADD (.gpr 3) .sp 40 false]

def setup (s : State) : State :=
  setupInstructions.foldl (fun t instr => execInstWithSvc noSyscalls instr t) s

def savedMemory (s : State) : Memory :=
  let frame := s.sp - 96#64
  let m := s.mem.write64 frame (s.readReg64 (.gpr 29))
  let m := m.write64 (frame + 8#64) (s.readReg64 (.gpr 30))
  let m := m.write64 (frame + 16#64) (s.readReg64 (.gpr 19))
  let m := m.write64 (frame + 24#64) (s.readReg64 (.gpr 20))
  let m := m.write64 (frame + 32#64) (s.readReg64 (.gpr 21))
  let m := m.write64 (frame + 40#64) (s.readReg64 (.gpr 22))
  let m := m.write64 (frame + 48#64) (s.readReg64 (.gpr 23))
  let m := m.write64 (frame + 56#64) (s.readReg64 (.gpr 24))
  let m := m.write64 (frame + 64#64) (s.readReg64 (.gpr 25))
  let m := m.write64 (frame + 72#64) (s.readReg64 (.gpr 26))
  let m := m.write64 (frame + 80#64) (s.readReg64 (.gpr 27))
  m.write64 (frame + 88#64) (s.readReg64 (.gpr 28))

def setupMemory (s : State) : Memory :=
  let saved := savedMemory s
  let sp := s.sp - 192#64
  let sample := s.readReg64 .x1
  let m := saved.write64 (sp + 80#64) (saved.read64 sample)
  let m := m.write64 (sp + 88#64) (saved.read64 (sample + 8#64))
  let m := m.write64 (sp + 16#64) 16
  let m := m.write64 sp 40
  let m := m.write64 (sp + 8#64) 24
  let m := m.write64 (sp + 24#64) 0
  let m := m.write64 (sp + 32#64) 0
  m.write64 (sp + 40#64) 40

def SetupReady (s : State) : Prop :=
  s.spAligned = true ∧ 192 ≤ s.sp.toNat ∧
  s.mem.canRead (s.readReg64 .x1) 8 = true ∧
  s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true ∧
  ∀ i < 24, s.mem.canWrite (s.sp - 192#64 + BitVec.ofNat 64 (8 * i)) 8 = true

def SetupExpected : Prop :=
  ∀ s, SetupReady s →
    let t := setup s
    t.sp = s.sp - 192#64 ∧ t.pc = s.pc + 108#64 ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.sp - 192#64 + 80#64 ∧
      t.readReg64 .x2 = s.sp - 192#64 ∧ t.readReg64 (.gpr 3) = s.sp - 192#64 + 40#64 ∧
      t.readReg64 (.gpr 20) = s.readReg64 .x2 ∧ t.mem = setupMemory s

end Quic.HpMask.ARM64

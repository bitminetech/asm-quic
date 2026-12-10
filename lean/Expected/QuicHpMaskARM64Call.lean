import Expected.QuicHpMaskARM64

namespace Quic.HpMask.ARM64
open Arm64

def checkedStatus (s : State) : State :=
  execInstWithSvc noSyscalls (.cbz .W64 true .x0 12) s

def copyBlock (s : State) : State :=
  let loaded := execInstWithSvc noSyscalls (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 64)) s
  execInstWithSvc noSyscalls (.stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 20) 0)) loaded

def commitMask (s : State) : State :=
  let t := checkedStatus s
  if s.readReg64 .x0 = 0#64 then copyBlock t else t

def copyReady (s : State) : Prop :=
  s.spAligned = true ∧
  s.mem.canRead (s.sp + 64) 8 = true ∧ s.mem.canRead (s.sp + 72) 8 = true ∧
  s.mem.canWrite (s.readReg64 (.gpr 20)) 8 = true ∧
  s.mem.canWrite (s.readReg64 (.gpr 20) + 8) 8 = true

def copyMemory (s : State) : Memory :=
  let mask := s.readReg64 (.gpr 20)
  let low := s.mem.readSized .X64 false (s.sp + 64)
  let high := s.mem.readSized .X64 false (s.sp + 72)
  (s.mem.writeSized .X64 mask low).writeSized .X64 (mask + 8) high

def CommitMaskExpected : Prop :=
  ∀ s, (s.readReg64 .x0 = 0#64 → copyReady s) →
    let t := commitMask s
    t.pc = s.pc + 12 ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.mem = if s.readReg64 .x0 = 0#64 then copyMemory s else s.mem

def MaskTailDecodeExpected : Prop :=
  ∀ profile, profile = .linuxArm64 ∨ profile = .macosArm64 ∨ profile = .windowsArm64 →
    ((words profile).drop 28 |>.take 3).map Arm64.decode =
      [some (.cbz .W64 true .x0 12),
       some (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 64)),
       some (.stp .W64 (.gpr 9) (.gpr 10) (.Offset (.gpr 20) 0))]

def MaskTailLoaded (s : State) : Prop :=
  s.pc.toNat % 4 = 0 ∧ (s.pc + 4#64).toNat % 4 = 0 ∧ (s.pc + 8#64).toNat % 4 = 0 ∧
  s.mem.canExec s.pc 4 = true ∧ s.mem.canExec (s.pc + 4#64) 4 = true ∧
  s.mem.canExec (s.pc + 8#64) 4 = true ∧
  s.mem.read32 s.pc = 0xb5000060 ∧ s.mem.read32 (s.pc + 4#64) = 0xa9442be9 ∧
  s.mem.read32 (s.pc + 8#64) = 0xa9002a89

def MaskTailReplayExpected : Prop :=
  ∀ profile base s, s.status = .Running → MaskTailLoaded s →
    (s.readReg64 .x0 = 0#64 → copyReady s) →
    Arm64.Steps (program profile base) s (commitMask s)

end Quic.HpMask.ARM64

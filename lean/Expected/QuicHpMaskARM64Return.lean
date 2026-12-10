import Expected.QuicHpMaskARM64Call

namespace Quic.HpMask.ARM64
open Arm64

def restoreInstructions : List Instr :=
  [.addSubImm .W64 .ADD .sp .sp 96 false,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

def restore (s : State) : State :=
  restoreInstructions.foldl (fun t instr => execInstWithSvc noSyscalls instr t) s

def RestoreReady (s : State) : Prop :=
  s.spAligned = true ∧ s.sp.toNat + 192 < 2^64 ∧
  ∀ i < 12, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i)) 8 = true

def RestoreExpected : Prop :=
  ∀ s, RestoreReady s →
    let t := restore s
    t.mem = s.mem ∧ t.status = s.status ∧
    t.sp = s.sp + 192#64 ∧ t.pc = s.mem.read64 (s.sp + 104#64) ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 (.gpr 29) = s.mem.read64 (s.sp + 96#64) ∧
    t.readReg64 .lr = s.mem.read64 (s.sp + 104#64) ∧
    (∀ i : Fin 10, t.readReg64 (.gpr (BitVec.ofNat 5 (19 + i.val))) =
      s.mem.read64 (s.sp + BitVec.ofNat 64 (112 + 8 * i.val)))

end Quic.HpMask.ARM64

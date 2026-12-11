import Expected.QuicSlotARM64

namespace Quic.Slot.ARM64

open Arm64

def CandidateExpected : Prop :=
  ∀ p s,
    s.mem.canRead (s.readReg64 (.gpr 2)) 8 = true →
    s.mem.canRead (s.readReg64 (.gpr 0)) 8 = true →
    let handle := s.readReg64 (.gpr 3)
    s.readReg64 (.gpr 7) = (handle.setWidth 32).setWidth 64 →
    let t := eval p s [5, 6, 7, 8, 9]
    let off := candidate (readInput s 0) (readInput s 2) handle
    t.readReg64 (.gpr 7) = off ∧
    t.readReg64 (.gpr 6) = s.readReg64 (.gpr 4) + off ∧
    t.mem = s.mem ∧ t.status = s.status ∧ t.pc = s.pc + 20

def GenerationExpected : Prop :=
  ∀ p s,
    let address := s.readReg64 (.gpr 6)
    s.mem.canRead address 4 = true →
    let t := eval p s [10, 11, 12]
    let matched := s.mem.read32 address = generation (s.readReg64 (.gpr 3))
    t.mem = s.mem ∧ t.status = s.status ∧ t.pc = s.pc + (if matched then 12 else 20)

def InUseExpected : Prop :=
  ∀ p s,
    let address := s.readReg64 (.gpr 6) + 4
    s.mem.canRead address 4 = true →
    let t := eval p s [13, 14]
    t.mem = s.mem ∧ t.status = s.status ∧
    t.pc = s.pc + (if s.mem.read32 address = 0 then 8 else 12)

def OutputExpected : Prop :=
  ∀ p s (reject : Bool),
    s.mem.canWrite (s.readReg64 (.gpr 5)) 8 = true →
    let t := eval p s (if reject then [15, 16, 17, 18] else [16, 17, 18])
    let offset := if reject then 0 else s.readReg64 (.gpr 7)
    t.mem = s.mem.write64 (s.readReg64 (.gpr 5)) offset ∧
    t.readReg64 (.gpr 0) = 0 ∧ t.status = s.status ∧
    t.sp = s.sp ∧ t.pc = s.readReg64 (.gpr 30)

end Quic.Slot.ARM64

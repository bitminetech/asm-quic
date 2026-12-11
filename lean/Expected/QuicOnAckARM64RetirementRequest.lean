import Models.QuicOnAckARM64Rebound
import Expected.QuicOnAckARM64Removal

namespace Quic.OnAck.ARM64.Rebound

open Arm64

def recordGoneRequest (s : Arm64.State) : Word := s.sp + 144#64

def recordGoneHead (s : Arm64.State) : Memory :=
  (s.mem.write64 (recordGoneRequest s) (reg s 19#5 - reg s 27#5)).write64
    (recordGoneRequest s + 8#64) (reg s 0#5 - reg s 27#5)

def recordGoneMemory (s : Arm64.State) : Memory :=
  (recordGoneHead s).write64 (recordGoneRequest s + 16#64) 1#64

structure RecordGoneSetupMemory (base : Word) (s : Arm64.State) : Prop where
  image : ∀ i : Fin 8, code base
    (if i.val < 3 then s.mem else if i.val < 5 then recordGoneHead s else recordGoneMemory s)
    (0x1cc + 4 * i.val)
  aligned : s.spAligned = true
  writeHead : s.mem.canWrite (recordGoneRequest s) 8 = true ∧
    s.mem.canWrite (recordGoneRequest s + 8#64) 8 = true
  writeTail : (recordGoneHead s).canWrite (recordGoneRequest s + 16#64) 8 = true

/-- The final seven setup operations and the direct call to the portable
retirement entry on the relinked 8cf85f8 ARM64 profiles. -/
def RetirementSetupExpected : Prop :=
  ∀ (base target : Word) (s : Arm64.State), s.status = .Running →
    s.pc = addr base 0x1cc → RecordGoneSetupMemory base s →
    addr base 0x1e8 - 1656#64 = target →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = target ∧ t.sp = s.sp ∧ t.mem = recordGoneMemory s ∧
      reg t 30#5 = addr base 0x1ec ∧ reg t 0#5 = reg s 27#5 ∧
      reg t 1#5 = recordGoneRequest s ∧
      (∀ r, r ≠ 0#5 → r ≠ 1#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 30#5 → reg t r = reg s r) ∧
      events.length = 8

/-- The request reconstructs both address-space-relative pointers and sets the
acknowledged selector. These are reads of the bytes actually written above. -/
def RetirementRequestExpected : Prop :=
  ∀ s : Arm64.State,
    reg s 27#5 + (recordGoneMemory s).read64 (recordGoneRequest s) = reg s 19#5 ∧
    reg s 27#5 + (recordGoneMemory s).read64 (recordGoneRequest s + 8#64) = reg s 0#5 ∧
    (recordGoneMemory s).read64 (recordGoneRequest s + 16#64) = 1#64

end Quic.OnAck.ARM64.Rebound

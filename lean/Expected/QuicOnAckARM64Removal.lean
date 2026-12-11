import Expected.QuicOnAckARM64Portable
import Requirements.QuicOnAck

namespace Quic.OnAck.ARM64.Portable

open Arm64

def removalRanges (s : Arm64.State) : List Range :=
  (List.range (reg s 22#5).toNat).map fun i =>
    let a := rangeAddress (reg s 21#5) i
    ⟨(s.mem.read64 a).toNat, (s.mem.read64 (a + 8#64)).toNat⟩

def removalAck (s : Arm64.State) : Ack :=
  ⟨(reg s 20#5).toNat, removalRanges s, reg s 23#5⟩

def removalInfo (s : Arm64.State) : Word := s.mem.read64 (reg s 0#5 + 16#64)

def retirementReturn (before after : Arm64.State) : Prop :=
  after.status = .Running ∧ after.sp = before.sp ∧
  (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 29 → reg after r = reg before r) ∧
  (∀ i < (reg before 22#5).toNat, ∀ j : Fin 2,
    let a := rangeAddress (reg before 21#5) i + BitVec.ofNat 64 (8 * j.val)
    after.mem.read64 a = before.mem.read64 a) ∧
  (∀ offset : Word, offset = 0x890#64 ∨ offset = 0x898#64 ∨ offset = 0x8a0#64 ∨
    offset = 0x8a8#64 →
    after.mem.read64 (reg before 19#5 + offset) = before.mem.read64 (reg before 19#5 + offset)) ∧
  (∀ offset : Word, offset = 0#64 ∨ offset = 32#64 →
    after.mem.read64 (before.sp + offset) = before.mem.read64 (before.sp + offset)) ∧
  (∀ offset : Word, offset = 0#64 ∨ offset = 8#64 →
    after.mem.read64 (reg before 0#5 + offset) = before.mem.read64 (reg before 0#5 + offset)) ∧
  after.mem.read64 (reg before 0#5 + 16#64) = removalInfo before &&& ~~~(0x01000000#64)

def saturatingRemove (before : Word) (delta : Nat) : Word :=
  BitVec.ofNat 64 (before.toNat - delta)

def retireBytes (s : Arm64.State) : Nat :=
  if (removalInfo s).getLsbD 26 then (removalInfo s &&& 0xffff#64).toNat else 0

def retireElicit (s : Arm64.State) : Nat :=
  if (removalInfo s).getLsbD 25 then 1 else 0

def retirementAccounting (before after : Arm64.State) : Prop :=
  let flight := reg before 19#5 + 0x8b0#64
  let spaceElicit := reg before 26#5 + 0x1e8#64
  after.mem.read64 flight = saturatingRemove (before.mem.read64 flight) (retireBytes before) ∧
  after.mem.read64 spaceElicit = saturatingRemove (before.mem.read64 spaceElicit) (retireElicit before)

def eligibleRetirement (s : Arm64.State) : Prop :=
  let space := (recordSpace (removalInfo s)).toNat
  (removalInfo s &&& 0x01000000#64 ≠ 0#64) ∧ space < 3 ∧
  (removalAck s).covers space (s.mem.read64 (reg s 0#5)).toNat = true ∧
  reg s 26#5 = reg s 19#5 + BitVec.ofNat 64 (344 + 496 * space)

/-- The unchecked legacy callee obligation applies only at its linked entry,
for a live ACKed packet under the caller's borrowed memory grants. The machine
execution must return to the supplied link. Frame ref writes are within the
callee's grants. The caller's selected local words, history and other ring
records can be included in the read-only footprint. -/
def LegacyRecordGoneAck (base target : Word) (Granted : Arm64.State → Prop)
    (ReadOnlyWord : Word → Prop) : Prop :=
  ∀ s : Arm64.State, s.status = .Running → s.pc = target →
    reg s 30#5 = addr base 0x1d4 → reg s 1#5 = 1#64 →
    eligibleRetirement s → Granted s → ∃ t events, Fetched (program base) s events t ∧
      t.pc = addr base 0x1d4 ∧ retirementReturn s t ∧ retirementAccounting s t ∧
      (∀ a, ReadOnlyWord a → t.mem.read64 a = s.mem.read64 a) ∧ code base t.mem 0x1d4

def retirementEntry (base target : Word) (s : Arm64.State) : Arm64.State :=
  ((((s.writeReg64 (.gpr 1#5) 1#64).setPC (addr base 0x1d0)).writeReg64 .lr
    (addr base 0x1d4))).setPC target

/-- Verified caller control and state at the retirement boundary, conditional
on the named callee execution and its independently stated return contract. -/
def RemovalExpected : Prop :=
  ∀ (base target : Word) (s : Arm64.State) (Granted : Arm64.State → Prop) (ReadOnlyWord : Word → Prop),
    s.status = .Running → s.pc = addr base 0x1cc →
    code base s.mem 0x1cc → code base s.mem 0x1d0 →
    addr base 0x1d0 - 1616#64 = target → eligibleRetirement s → Granted (retirementEntry base target s) →
    LegacyRecordGoneAck base target Granted ReadOnlyWord →
    ∃ t events, Fetched (program base) s events t ∧ t.pc = addr base 0x11c ∧
      retirementReturn s t ∧ retirementAccounting s t ∧ removalAck t = removalAck s ∧
      (∀ a, ReadOnlyWord a → t.mem.read64 a = s.mem.read64 a)

end Quic.OnAck.ARM64.Portable

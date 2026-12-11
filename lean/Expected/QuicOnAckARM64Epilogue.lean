import Expected.QuicOnAckARM64Prologue

namespace Quic.OnAck.ARM64.Portable

open Arm64

def returnArea (s : Arm64.State) : Word := s.sp + 48#64

def restoredSlot (r : BitVec 5) : Nat :=
  if r = 29#5 then 0 else if r = 30#5 then 1 else r.toNat - 17

def EpilogueExpected : Prop :=
  ∀ (base : Word) (s : Arm64.State), s.status = .Running → s.pc = addr base 0x304 →
    s.spAligned = true →
    (∀ i : Fin 9, code base s.mem (0x304 + 4 * i.val)) →
    (∀ i : Fin 12, s.mem.canRead (returnArea s + BitVec.ofNat 64 (8 * i.val)) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = s.mem.read64 (returnArea s + 8#64) ∧ t.sp = s.sp + 176#64 ∧
      t.mem = s.mem ∧ reg t 0#5 = 0#64 ∧
      (∀ r, 19 ≤ r.toNat → r.toNat ≤ 30 →
        reg t r = s.mem.read64 (returnArea s + BitVec.ofNat 64 (8 * restoredSlot r))) ∧
      (∀ r, r ≠ 0#5 → (r.toNat < 19 ∨ 30 < r.toNat) → reg t r = reg s r) ∧
      events.length = 9

/-- A zero-count call returns without a recovery load, state store, or internal call. -/
def ZeroCountExpected : Prop :=
  ∀ (base : Word) (s : Arm64.State), s.status = .Running → s.pc = base →
    PrologueMemory base s → loadedBody base (prologueMem s 8) →
    (∀ j : Fin 4,
      (prologueMem s 8).canRead (reg s 1#5 + BitVec.ofNat 64 (8 * j.val)) 8 = true) →
    (prologueMem s 8).read64 (reg s 1#5 + 16#64) = 0#64 →
    (∀ i : Fin 12, (prologueMem s 8).canRead
      (saveArea s + BitVec.ofNat 64 (8 * i.val)) 8 = true) →
    ∃ t events, Fetched (program base) s events t ∧ t.status = .Running ∧
      t.pc = reg s 30#5 ∧ t.sp = s.sp ∧ t.mem = prologueMem s 8 ∧
      reg t 0#5 = 0#64 ∧ (∀ r, 19 ≤ r.toNat → r.toNat ≤ 30 → reg t r = reg s r) ∧
      events.length = 24

end Quic.OnAck.ARM64.Portable

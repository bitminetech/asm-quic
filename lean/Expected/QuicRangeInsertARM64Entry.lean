import Expected.QuicRangeInsertARM64Iteration

namespace Quic.RangeInsert.ARM64
open Arm64

def entryCount (s : State) : Word := s.mem.read64 (w s 0 + 72)
def entryIndex (s : State) : Word := s.mem.read64 (w s 1)
def entryPN (s : State) : Word := s.mem.read64 (w s 2)

def entryValid (s : State) : Prop :=
  (entryCount s).toNat ≤ 12 ∧ (entryIndex s).toNat ≤ (entryCount s).toNat

instance (s : State) : Decidable (entryValid s) :=
  inferInstanceAs (Decidable (_ ≤ _ ∧ _ ≤ _))

def entryActive (s : State) : Prop := entryValid s ∧ (entryIndex s).toNat < 12

def adjustedCount (s : State) : Word :=
  if (entryCount s).toNat < 12 then entryCount s else entryCount s - 1

def entryTrace (base : Word) (s : State) : List Event :=
  [event base 0 (some (.read (w s 0 + 72))), event base 1 (some (.read (w s 1))),
    event base 2, event base 3] ++
  (if 12 < (entryCount s).toNat then [event base 30, event base 31]
   else [event base 4, event base 5] ++
    (if (entryCount s).toNat < (entryIndex s).toNat then [event base 30, event base 31]
     else [event base 6, event base 7] ++
      (if (entryIndex s).toNat = 12 then [event base 28, event base 29]
       else [event base 8, event base 9] ++
        (if (entryCount s).toNat < 12 then [] else [event base 10]) ++
        [event base 11 (some (.read (w s 2))), event base 12, event base 13])))

def EntryExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base →
    s.mem.canRead (w s 0 + 72) 8 = true → s.mem.canRead (w s 1) 8 = true →
    s.mem.canRead (w s 2) 8 = true →
    ∃ t, Traced base (entryTrace base s) s t ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 6 ≤ r.toNat → t.regs.read r = s.regs.read r) ∧
      (entryActive s → t.pc = base + 56 ∧ w t 0 = w s 0 ∧ w t 1 = entryIndex s ∧
        w t 2 = entryPN s ∧ w t 3 = adjustedCount s ∧ w t 4 = w s 0 + 80 ∧
        w t 5 = adjustedCount s) ∧
      (¬ entryActive s → t.pc = w s 30 ∧ w t 0 = if entryValid s then 0 else 2)

end Quic.RangeInsert.ARM64

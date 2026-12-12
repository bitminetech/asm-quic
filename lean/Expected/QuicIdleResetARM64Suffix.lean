import Expected.QuicIdleResetARM64Call

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

def deadlineOffsets (i : Nat) (duration now : Word) : List Nat :=
  [i, i+1] ++
    if (duration + now).toNat < now.toNat then [i+4, i+5]
    else [i+2, i+3] ++ if duration + now = disabled then [i+4, i+5] else []

def DeadlineTailExpected : Prop :=
  ∀ (base : Word) (i : Nat), (i = 38 ∨ i = 60) →
    ∀ (s : State), s.pc = addr base i → s.status = .Running → HasImage base s.mem →
      ∃ t, Fetched (program base) s
          ((deadlineOffsets i (ptr s 9) (ptr s 11)).map (plain base)) t ∧
        t.pc = addr base (i+7) ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
        ptr t 9 = reserveDisabled (checkedAdd (ptr s 9) (ptr s 11)) ∧
        (∀ r, r ≠ 9 → ptr t r = ptr s r)

def idealMax (l r : Word) : Word := if r.toNat < l.toNat then l else r

def activeOffsets (base frame clock : Word) (idle now : Word) (pto : Option Word) : List Event :=
  let clamp := [plain base 42, plain base 43]
  plain base 27 :: match pto with
  | none => clamp
  | some period =>
    [(addr base 28, [(frame+56, 8)], []), (addr base 29, [(frame+40, 8)], []),
     plain base 30, plain base 31] ++
    if (period+period).toNat < period.toNat then clamp else
      [plain base 32, plain base 33] ++
      if (period+period+period).toNat < period.toNat then clamp else
        [plain base 34, plain base 35, (addr base 36, [(frame+24, 8)], []),
         (addr base 37, [(clock, 8)], [])] ++
        (deadlineOffsets 38 (idealMax idle (period+period+period)) now).map (plain base)

def activeStatus (pto : Option Word) : Word := if pto.isSome then 0 else 2

structure IdleReturnState (base : Word) (s : State) (clock idle now : Word) (pto : Option Word) : Prop where
  pc : s.pc = addr base 27
  alive : s.status = .Running
  image : HasImage base s.mem
  aligned : s.spAligned = true
  status : ptr s 0 = activeStatus pto
  stackRead : ∀ k ∈ [24, 40, 56], s.mem.canRead (s.sp+k) 8 = true
  clockRead : s.mem.canRead clock 8 = true
  clockSlot : s.mem.read64 (s.sp+24) = clock
  idleSlot : s.mem.read64 (s.sp+40) = idle
  clockValue : s.mem.read64 clock = now
  ptoSlot : ∀ p, pto = some p → s.mem.read64 (s.sp+56) = p

def IdleActiveExpected : Prop :=
  ∀ base s clock idle now pto, IdleReturnState base s clock idle now pto →
    idle ≠ 0 →
    ∃ t, Fetched (program base) s (activeOffsets base s.sp clock idle now pto) t ∧
      t.pc = addr base 45 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ptr t 9 = checkedIdle now idle pto ∧
      (∀ r : BitVec 5, r ≠ 1 → r ≠ 9 → r ≠ 10 → r ≠ 11 → ptr t r = ptr s r)

end Quic.IdleReset.ARM64

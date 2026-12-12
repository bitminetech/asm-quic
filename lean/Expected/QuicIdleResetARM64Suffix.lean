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

def pingOffsets (base frame clock : Word) (ms now : Word) : List Event :=
  plain base 49 :: if ms = 0 then [plain base 66] else
    ([50,51,52,53,54,55].map (plain base)) ++
    if maxMilliseconds < ms.toNat then [plain base 64, plain base 65] else
      [plain base 56, plain base 57,
       (addr base 58, [(frame+24, 8)], []), (addr base 59, [(clock, 8)], [])] ++
      (deadlineOffsets 60 (ms*1000) now).map (plain base)

structure PingState (base : Word) (s : State) (clock ms now : Word) : Prop where
  pc : s.pc = addr base 49
  alive : s.status = .Running
  image : HasImage base s.mem
  aligned : s.spAligned = true
  stackRead : s.mem.canRead (s.sp+24) 8 = true
  clockRead : s.mem.canRead clock 8 = true
  clockSlot : s.mem.read64 (s.sp+24) = clock
  milliseconds : ptr s 9 = ms
  clockValue : s.mem.read64 clock = now

def PingExpected : Prop :=
  ∀ base s clock ms now, PingState base s clock ms now →
    ∃ t, Fetched (program base) s (pingOffsets base s.sp clock ms now) t ∧
      t.pc = addr base 67 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      ptr t 9 = checkedPing now ms ∧
      (∀ r : BitVec 5, r ≠ 1 → r ≠ 9 → r ≠ 11 → ptr t r = ptr s r)

def idleStoreTrace (base frame conn keep : Word) : List Event :=
  [(addr base 45, [(frame+16, 8)], []), (addr base 46, [], [(conn+idleOffset, 8)]),
   (addr base 47, [(frame+32, 8)], []), (addr base 48, [(keep, 8)], [])]

def finishTrace (base frame conn : Word) : List Event :=
  [(addr base 67, [], [(conn+pingOffset, 8)]), plain base 68,
   (addr base 69, [(frame, 16)], []), plain base 70]

structure IdleStoreState (base : Word) (s : State) (conn keep ms : Word) : Prop where
  pc : s.pc = addr base 45
  alive : s.status = .Running
  image : HasImage base s.mem
  postImage : HasImage base (s.mem.write64 (conn+idleOffset) (ptr s 9))
  aligned : s.spAligned = true
  connRead : s.mem.canRead (s.sp+16) 8 = true
  keepSlotRead : s.mem.canRead (s.sp+32) 8 = true
  keepRead : s.mem.canRead keep 8 = true
  idleWrite : s.mem.canWrite (conn+idleOffset) 8 = true
  connSlot : s.mem.read64 (s.sp+16) = conn
  keepSlot : (s.mem.write64 (conn+idleOffset) (ptr s 9)).read64 (s.sp+32) = keep
  keepMs : (s.mem.write64 (conn+idleOffset) (ptr s 9)).read64 keep = ms

def IdleStoreExpected : Prop :=
  ∀ base s conn keep ms, IdleStoreState base s conn keep ms →
    ∃ t, Fetched (program base) s (idleStoreTrace base s.sp conn keep) t ∧
      t.pc = addr base 49 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write64 (conn+idleOffset) (ptr s 9) ∧ ptr t 0 = conn ∧ ptr t 9 = ms ∧
      (∀ r : BitVec 5, r ≠ 0 → r ≠ 2 → r ≠ 9 → ptr t r = ptr s r)

structure FinishState (base : Word) (s : State) (fp lr : Word) : Prop where
  pc : s.pc = addr base 67
  alive : s.status = .Running
  image : HasImage base s.mem
  postImage : HasImage base (s.mem.write64 (ptr s 0+pingOffset) (ptr s 9))
  aligned : s.spAligned = true
  fpRead : s.mem.canRead s.sp 8 = true
  lrRead : s.mem.canRead (s.sp+8) 8 = true
  pingWrite : s.mem.canWrite (ptr s 0+pingOffset) 8 = true
  fpSlot : (s.mem.write64 (ptr s 0+pingOffset) (ptr s 9)).read64 s.sp = fp
  lrSlot : (s.mem.write64 (ptr s 0+pingOffset) (ptr s 9)).read64 (s.sp+8) = lr

def FinishExpected : Prop :=
  ∀ base s fp lr, FinishState base s fp lr →
    ∃ t, Fetched (program base) s (finishTrace base s.sp (ptr s 0)) t ∧
      t.pc = lr ∧ t.status = .Running ∧ t.sp = s.sp+64 ∧
      t.mem = s.mem.write64 (ptr s 0+pingOffset) (ptr s 9) ∧
      ptr t 0 = 0 ∧ ptr t 29 = fp ∧ ptr t 30 = lr ∧
      (∀ r : BitVec 5, r ≠ 0 → r ≠ 29 → r ≠ 30 → ptr t r = ptr s r)

end Quic.IdleReset.ARM64

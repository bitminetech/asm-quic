import Expected.QuicRangesRemoveARM64Call

namespace Quic.RangesRemove.ARM64
open Arm64

inductive Access where
  | read (addr : Word)
  | write (addr : Word)
  | readByte (addr : Word)
  | writeByte (addr : Word)
  | readPair (addr : Word)
  | writePair (addr : Word)
  deriving DecidableEq

structure Event where
  pc : Word
  data : Option Access
  deriving DecidableEq

def event (base : Word) (site : Nat) (data : Option Access := none) : Event :=
  ⟨base + BitVec.ofNat 64 (4*site), data⟩

def observe (base : Word) (s : State) (site : Nat) : Event :=
  event base site (match site with
    | 0 => .some (.readByte (s.readReg64 (.gpr 0)))
    | 1 => .some (.readPair (s.readReg64 (.gpr 1)))
    | 11 => .some (.readPair (s.readReg64 (.gpr 7)))
    | 12 => .some (.writePair (s.readReg64 (.gpr 7) - 16))
    | 16 => .some (.writeByte (s.readReg64 (.gpr 0)))
    | _ => none)

inductive Traced (base : Word) : List Event → State → State → Prop where
  | nil (s : State) : Traced base [] s s
  | next {s t u : State} {site : Fin words.length} {e : Event} {es : List Event}
      (pc : s.pc = base + BitVec.ofNat 64 (4*site.val))
      (observation : observe base s site.val = e)
      (step : Step (program base) s t) (tail : Traced base es t u) :
        Traced base (e::es) s u

def iterationTrace (base src : Word) : List Event :=
  [event base 7, event base 8, event base 9, event base 10,
    event base 11 (.some (.readPair src)), event base 12 (.some (.writePair (src-16))),
    event base 13, event base 14]

def exitTrace (base space : Word) : List Event :=
  [event base 7, event base 8, event base 9, event base 15,
    event base 16 (.some (.writeByte space)), event base 17, event base 18]

def preloadTrace (base : Word) (s : State) : List Event :=
  [event base 0 (.some (.readByte (s.readReg64 (.gpr 0)))),
    event base 1 (.some (.readPair (s.readReg64 (.gpr 1)))), event base 2]

def rejectTrace (base : Word) : List Event := [event base 19, event base 20]

def entryTrace (base : Word) (s : State) : List Event :=
  preloadTrace base s ++
    (if (capacity s).toNat < (count s).toNat then event base 3 :: rejectTrace base
     else if (count s).toNat ≤ (index s).toNat then
       [event base 3, event base 4, event base 5] ++ rejectTrace base
     else [event base 3, event base 4, event base 5, event base 6])

def loopTrace (base space : Word) (cursor fuel : Nat) : List Event :=
  Nat.rec (motive := fun _ => Nat → List Event)
    (fun _ => []) (fun _ rest i => iterationTrace base (rangeAddr space (i+1)) ++ rest (i+1)) fuel cursor

def callTrace (base : Word) (s : State) : List Event :=
  let n := (count s).toNat
  let i := (index s).toNat
  let space := s.readReg64 (.gpr 0)
  if n ≤ (capacity s).toNat ∧ i < n then entryTrace base s ++ loopTrace base space i (n - 1 - i) ++ exitTrace base space
  else entryTrace base s

def IterationTraceExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 28 →
    (s.readReg64 (.gpr 2) + 1).toNat < (s.readReg64 (.gpr 4)).toNat →
    ShiftAvailable s → DisjointCode base s →
    ∃ t, Traced base (iterationTrace base (rangeSource s)) s t ∧
      t.pc = base + 28 ∧ t.status = .Running ∧ t.mem = shiftedRAM s ∧
      t.sp = s.sp ∧ t.readReg64 (.gpr 2) = s.readReg64 (.gpr 2) + 1 ∧
      (∀ reg : BitVec 5, reg ≠ 2 → reg ≠ 6 → reg ≠ 7 → reg ≠ 3 → reg ≠ 8 →
        t.regs.read reg = s.regs.read reg)

def ExitTraceExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 28 →
    (s.readReg64 (.gpr 4)).toNat ≤ (s.readReg64 (.gpr 2) + 1).toNat →
    s.mem.canWrite (s.readReg64 (.gpr 0)) 1 = true →
    (∀ j, j < 84 →
      s.readReg64 (.gpr 0) ≠ base + BitVec.ofNat 64 j) →
    ∃ t, Traced base (exitTrace base (s.readReg64 (.gpr 0))) s t ∧ t.readReg64 (.gpr 0) = 0 ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write8 (s.readReg64 (.gpr 0)) ((s.readReg64 (.gpr 4) - 1).setWidth 8) ∧
      (∀ reg : BitVec 5, reg ≠ 0 → reg ≠ 4 → reg ≠ 6 → t.regs.read reg = s.regs.read reg)

def EntryTraceExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base →
    s.mem.canRead (s.readReg64 (.gpr 0)) 1 = true →
    s.mem.canRead (s.readReg64 (.gpr 1)) 8 = true →
    s.mem.canRead (s.readReg64 (.gpr 1) + 8) 8 = true →
    ∃ t,
      Traced base (entryTrace base s) s t ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ reg : BitVec 5, reg ≠ 0 → reg ≠ 3 → reg ≠ 2 → reg ≠ 4 → reg ≠ 5 →
        t.regs.read reg = s.regs.read reg) ∧
      (accepted s → t.pc = base + 28 ∧ t.readReg64 (.gpr 0) = s.readReg64 (.gpr 0) ∧
        t.readReg64 (.gpr 2) = index s ∧ t.readReg64 (.gpr 4) = count s ∧
        t.readReg64 (.gpr 5) = s.readReg64 (.gpr 0) + 8) ∧
      (¬ accepted s → t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) = 2)

def CallTraceExpected : Prop :=
  ∀ base s, CallEntry base s →
    ∃ t, Traced base (callTrace base s) s t ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 (.gpr 0) = (Quic.RangesRemove.status (count s).toNat (index s).toNat (capacity s).toNat).toBitVec ∧
      t.mem = callMemory s ∧
      (∀ reg : BitVec 5, 9 ≤ reg.toNat → t.regs.read reg = s.regs.read reg)

def ObservedTraceExpected : Prop :=
  ∀ base s t, CallEntry base s → CallEntry base t →
    s.readReg64 (.gpr 0) = t.readReg64 (.gpr 0) → s.readReg64 (.gpr 1) = t.readReg64 (.gpr 1) →
    count s = count t → index s = index t → capacity s = capacity t → s.readReg64 (.gpr 30) = t.readReg64 (.gpr 30) →
    ∃ events u v, Traced base events s u ∧ Traced base events t v ∧ u.pc = v.pc

end Quic.RangesRemove.ARM64

import Models.QuicRangeInsertARM64

namespace Quic.RangeInsert.ARM64
open Arm64

def w (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)

def destination (s : State) : Word := w s 4 + (w s 5 <<< (4 : Nat))

def copied (s : State) : Memory :=
  let dest := destination s
  (s.mem.write64 dest (s.mem.read64 (dest - 16))).write64
    (dest + 8) (s.mem.read64 (dest - 8))

def IterationAvailable (s : State) : Prop :=
  let dest := destination s
  s.mem.canRead (dest - 16) 8 = true ∧ s.mem.canRead (dest - 8) 8 = true ∧
  s.mem.canWrite dest 8 = true ∧ s.mem.canWrite (dest + 8) 8 = true

def StoreDisjointImage (base : Word) (s : State) : Prop :=
  ∀ (i j : Nat), i < 8 → j < 128 →
    destination s + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j ∧
    (destination s + 8) + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

inductive Access where
  | read (addr : Word)
  | write (addr : Word)
  deriving DecidableEq

structure Event where
  pc : Word
  data : Option Access
  deriving DecidableEq

def event (base : Word) (site : Nat) (data : Option Access := none) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), data⟩

def observe (base : Word) (s : State) (site : Nat) : Event :=
  event base site (match site with
    | 0 => some (.read (w s 0 + 72))
    | 1 => some (.read (w s 1))
    | 11 => some (.read (w s 2))
    | 17 => some (.read (w s 6 - 16))
    | 18 => some (.read (w s 6 - 8))
    | 19 | 24 => some (.write (w s 6))
    | 20 | 25 => some (.write (w s 6 + 8))
    | 27 => some (.write (w s 0 + 72))
    | _ => none)

inductive Traced (base : Word) : List Event → State → State → Prop where
  | nil (s : State) : Traced base [] s s
  | next {s t u : State} {site : Fin words.length} {e : Event} {es : List Event}
      (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val))
      (observation : observe base s site.val = e)
      (step : Step (program base) s t) (tail : Traced base es t u) :
        Traced base (e :: es) s u

def iterationTrace (base dest : Word) : List Event :=
  [event base 14, event base 15, event base 16,
    event base 17 (some (.read (dest - 16))), event base 18 (some (.read (dest - 8))),
    event base 19 (some (.write dest)), event base 20 (some (.write (dest + 8))),
    event base 21, event base 22]

def IterationExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 56 →
    (w s 1).toNat < (w s 5).toNat →
    IterationAvailable s → StoreDisjointImage base s →
    ∃ t, Traced base (iterationTrace base (destination s)) s t ∧
      t.pc = base + 56 ∧ t.status = .Running ∧ t.mem = copied s ∧
      t.sp = s.sp ∧ w t 5 = w s 5 - 1 ∧
      (∀ reg : BitVec 5, reg ≠ 5 → reg ≠ 6 → reg ≠ 7 → reg ≠ 8 →
        t.regs.read reg = s.regs.read reg)

end Quic.RangeInsert.ARM64

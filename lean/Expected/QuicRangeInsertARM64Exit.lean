import Expected.QuicRangeInsertARM64Iteration

namespace Quic.RangeInsert.ARM64
open Arm64

def singleton (s : State) : Word := w s 4 + (w s 1 <<< (4 : Nat))

def exitMemory (s : State) : Memory :=
  ((s.mem.write64 (singleton s) (w s 2)).write64
    (singleton s + 8) (w s 2)).write64 (w s 0 + 72) (w s 3 + 1)

def ExitAvailable (base : Word) (s : State) : Prop :=
  ∀ a ∈ [singleton s, singleton s + 8, w s 0 + 72],
    s.mem.canWrite a 8 = true ∧
    ∀ (i j : Nat), i < 8 → j < 128 →
      a + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def exitTrace (base dest space : Word) : List Event :=
  [event base 14, event base 15, event base 23, event base 24 (some (.write dest)),
    event base 25 (some (.write (dest + 8))), event base 26,
    event base 27 (some (.write (space + 72))), event base 28, event base 29]

def ExitExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.status = .Running → s.pc = base + 56 →
    (w s 5).toNat ≤ (w s 1).toNat →
    ExitAvailable base s →
    ∃ t, Traced base (exitTrace base (singleton s) (w s 0)) s t ∧
      t.pc = w s 30 ∧ t.status = .Running ∧ t.mem = exitMemory s ∧
      t.sp = s.sp ∧ w t 0 = 0 ∧
      (∀ r : BitVec 5, r ≠ 0 → r ≠ 3 → r ≠ 6 → t.regs.read r = s.regs.read r)

end Quic.RangeInsert.ARM64

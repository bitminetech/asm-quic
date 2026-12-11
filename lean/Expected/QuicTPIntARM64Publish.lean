import Expected.QuicTPIntARM64Capacity

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def publishSetupTrace (base : Word) (s : State) : List Observation :=
  [⟨addr base 78, [], [(ptr s 22, 8)]⟩, ⟨addr base 79, [], []⟩]

def PublishSetupExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.pc = addr base 78 → s.status = .Running →
    s.mem.canWrite (ptr s 22) 8 = true → apart base 400 (ptr s 22) 8 →
    ∃ t, Fetched base s (publishSetupTrace base s) t ∧
      t.pc = addr base 80 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem.write64 (ptr s 22) (ptr s 2) ∧ ptr t 0 = ptr s 22 + 8 ∧
      (∀ i : BitVec 5, i ≠ 0 → ptr t i = ptr s i)

end Quic.TPInt.ARM64

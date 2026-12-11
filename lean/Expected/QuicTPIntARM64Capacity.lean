import Expected.QuicTPIntARM64StageBridge

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def stagedLength (s : State) : Word := ptr s 0 - ptr s 1

def capacityTrace (base : Word) : List Observation :=
  [⟨addr base 74, [], []⟩, ⟨addr base 75, [], []⟩, ⟨addr base 76, [], []⟩, ⟨addr base 77, [], []⟩]

def CapacityExpected : Prop :=
  ∀ (base : Word) (s : State), HasImage base s.mem → s.pc = addr base 74 →
    s.status = .Running →
    ∃ t, Fetched base s (capacityTrace base) t ∧
      t.pc = addr base (if (ptr s 21).toNat < (stagedLength s).toNat then 92 else 78) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ ptr t 0 = 1 ∧
      ptr t 2 = stagedLength s ∧
      (∀ i : BitVec 5, i ≠ 0 → i ≠ 2 → ptr t i = ptr s i)

end Quic.TPInt.ARM64

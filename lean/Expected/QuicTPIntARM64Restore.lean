import Expected.QuicTPIntARM64Capacity

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def restoreOffset (i : Nat) : Nat :=
  if i < 29 then 96 + 8 * (i - 19) else 80 + 8 * (i - 29)

def restoreTrace (base : Word) (s : State) : List Observation :=
  [⟨addr base 92, [], []⟩, ⟨addr base 93, [(s.sp + 160, 16)], []⟩,
   ⟨addr base 94, [(s.sp + 144, 16)], []⟩, ⟨addr base 95, [(s.sp + 128, 16)], []⟩,
   ⟨addr base 96, [(s.sp + 112, 16)], []⟩, ⟨addr base 97, [(s.sp + 96, 16)], []⟩,
   ⟨addr base 98, [(s.sp + 80, 16)], []⟩, ⟨addr base 99, [], []⟩]

def RestoreExpected : Prop :=
  ∀ (base : Word) (s : State),
    HasImage base s.mem → s.pc = addr base 92 → s.status = .Running →
    (s.writeReg64 .sp (s.sp + 80)).spAligned = true →
    (∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (80 + 8 * i.val)) 8 = true) →
    ∃ t, Fetched base s (restoreTrace base s) t ∧
      t.pc = s.mem.read64 (s.sp + 88) ∧ t.status = .Running ∧
      t.sp = s.sp + 176 ∧ t.mem = s.mem ∧ ptr t 0 = ptr s 0 ∧
      ptr t 18 = ptr s 18 ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 30 →
        ptr t i = s.mem.read64 (s.sp + BitVec.ofNat 64 (restoreOffset i.toNat)))

end Quic.TPInt.ARM64

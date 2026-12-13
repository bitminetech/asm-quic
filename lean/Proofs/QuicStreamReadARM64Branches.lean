import Proofs.QuicStreamReadARM64Memory

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline

theorem stepChoose {base stop : Address} {s : CPU} {i j : Nat} {cc : CondCode}
    {delta : Word} {condition : Prop} [Decidable condition]
    (hi : i < words.length) (op : instructions[i]'(by exact hi) = .bCond cc delta)
    (dest : BitVec.ofNat 64 (4*i) + delta = BitVec.ofNat 64 (4*j))
    (ready : Ready base stop s) (pc : s.pc = site base i)
    (guard : ConditionHolds cc s.pstate = decide condition) :
    Walk base stop [idle base i] s (advanceTo base (if condition then j else i+1) s) := by
  have step := stepCond hi op dest ready pc
  rw [guard] at step
  by_cases take : condition
  · rw [if_pos (decide_eq_true take)] at step
    rw [if_pos take]
    exact step
  · rw [if_neg (fun h => take (of_decide_eq_true h))] at step
    rw [if_neg take]
    exact step

theorem conditionBelow (a b : Word) : ConditionHolds .CC (compareFlags a b) = decide (a < b) := by
  change (! (compareFlags a b).c) = _
  rw [compareCarry]
  by_cases h : a < b
  · rw [decide_eq_true h, decide_eq_false (BitVec.not_le.mpr h)]
    rfl
  · rw [decide_eq_false h, decide_eq_true (BitVec.not_lt.mp h)]
    rfl

theorem conditionAboveEqual (a b : Word) :
    ConditionHolds .CS (compareFlags a b) = decide (b ≤ a) := compareCarry a b

def statusTail (resume : Address) (exit : Nat) (s : CPU) : CPU :=
  let code : Word := if exit = 60 then 2 else if exit = 62 then 1 else 0
  (s.writeReg64 (g 0) code).setPC resume

theorem returnAt {base resume : Word} {s : CPU} {exit : Nat}
    (valid : exit = 60 ∨ exit = 62 ∨ exit = 64)
    (ready : Ready base resume s) (pc : s.pc = site base exit) (link : reg s 30 = resume) :
    Walk base resume [idle base exit, idle base (exit+1)] s (statusTail resume exit s) := by
  rcases valid with rfl | rfl | rfl
  · have one := stepImm (i := 60) (d := 0) (v := 2) (by decide) rfl ready pc
    have two := stepReturn (i := 61) (by decide) rfl (ready.put 61 0 2) rfl
      (show reg (put base 61 s 0 2) 30 = resume by simpa using link)
    exact one.append two
  · have one := stepImm (i := 62) (d := 0) (v := 1) (by decide) rfl ready pc
    have two := stepReturn (i := 63) (by decide) rfl (ready.put 63 0 1) rfl
      (show reg (put base 63 s 0 1) 30 = resume by simpa using link)
    exact one.append two
  · have one := stepImm (i := 64) (d := 0) (v := 0) (by decide) rfl ready pc
    have two := stepReturn (i := 65) (by decide) rfl (ready.put 65 0 0) rfl
      (show reg (put base 65 s 0 0) 30 = resume by simpa using link)
    exact one.append two

end Quic.StreamRead.ARM64

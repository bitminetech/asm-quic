import Proofs.QuicFramesOutPayloadData

namespace Quic.FramesOut.Registered
open Quic.Baseline

theorem lowThree (x y : Address) :
    (x ||| y) &&& 7 = 0 ↔ x.toNat % 8 = 0 ∧ y.toNat % 8 = 0 := by
  have low (v : Address) : v.toNat % 8 = 0 ↔ v.setWidth 3 = 0 := by
    constructor
    · intro z
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth]
      exact z
    · intro z
      simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat z
  rw [low x, low y]
  have test (i : Nat) : (7#64).getLsbD i = decide (i < 3) := by
    rw [show 7#64 = (BitVec.allOnes 3).setWidth 64 from rfl,
      BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
    by_cases hi : i < 3
    · simp [hi,show i < 64 by omega]
    · simp [hi]
  constructor
  · intro eq
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i <;>
      have z := congrArg (fun w : Address => w.getLsbD i) eq <;>
      by_cases hi : i < 3
    all_goals simp [test,hi,BitVec.getLsbD_setWidth] at z ⊢
    all_goals first | exact z.1 | exact z.2
  · rintro ⟨a,b⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i
    have left := congrArg (fun w : BitVec 3 => w.getLsbD i) a
    have right := congrArg (fun w : BitVec 3 => w.getLsbD i) b
    by_cases hi : i < 3 <;> simp [test,hi,BitVec.getLsbD_setWidth] at left right ⊢
    exact fun _ => ⟨left,right⟩

theorem copyMask (b : Buffers) (q : State) (n : Nat) :
    (b.atByte n ||| sourceAt b q) &&& 7 = 0 ↔ copyAligned b q n := lowThree _ _

theorem sendCountSame {s t : State} (h : Same s t) (b : Buffers) :
    sendCount b s = sendCount b t := by
  unfold sendCount free
  rw [h.sent,h.app.length]

theorem copyAlignedSame {s t : State} (h : Same s t) (b : Buffers) (n : Nat) :
    copyAligned b s n ↔ copyAligned b t n := by
  unfold copyAligned sourceAt
  rw [h.sent]

end Quic.FramesOut.Registered

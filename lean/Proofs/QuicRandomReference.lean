import Reference.QuicRandom

namespace Quic.Random

theorem blockSize (key : List UInt8) (c : Counter) : (block key c).length = 32 := by
  simp [block]

theorem empty (key : List UInt8) (c : Counter) : draw key c 0 = ([],c) := by
  rw [draw,if_pos rfl]

theorem more (key : List UInt8) (c : Counter) {n : Nat} (h : 0 < n) :
    draw key c n = ((block key c).take (min 32 n) ++ (draw key (c+1) (n-min 32 n)).1,
      (draw key (c+1) (n-min 32 n)).2) := by
  rw [draw,if_neg (Nat.ne_of_gt h)]

def blocks (n : Nat) := (n+31)/32

theorem decrease {n : Nat} (h : 0 < n) : blocks n = blocks (n-min 32 n)+1 := by
  unfold blocks
  omega

theorem exactDraw (key : List UInt8) (c : Counter) (n : Nat) :
    (draw key c n).1.length = n ∧ (draw key c n).2 = c + BitVec.ofNat 64 (blocks n) := by
  induction n using Nat.strongRecOn generalizing c with
  | ind n ih =>
    by_cases zero : n = 0
    · subst n; simp [empty,blocks]
    have pos : 0 < n := by omega
    obtain ⟨len,ctr⟩ := ih (n-min 32 n) (by omega) (c+1)
    rw [more key c pos]
    simp only [List.length_append,List.length_take,blockSize,len,ctr,decrease pos,
      BitVec.ofNat_add,BitVec.add_assoc]
    exact ⟨by omega,by rw [BitVec.add_comm (1 : Counter)];rfl⟩

#print axioms exactDraw
end Quic.Random

import Expected.QuicMessageHashMemory

namespace Quic.MessageHash
open Quic.Baseline

variable {tls a b : Address} {m s t : View} {xs : List UInt8} {k n : Nat} {data : ByteArray}

@[simp] theorem hashLen (data : ByteArray) : (hashed data).length = 32 := by simp [hashed]
@[simp] theorem resultLen (data : ByteArray) : (replace data).length = 36 := by simp [replace,header]

theorem addOffset (tls : Address) (i j : Nat) :
    offset tls i + BitVec.ofNat 64 j = offset tls (i+j) := by
  rw [offset,offset,BitVec.ofNat_add,BitVec.add_assoc]

theorem offsetInj {i j : Nat} (hi : i < 8168) (hj : j < 8168)
    (eq : offset tls i = offset tls j) : i = j := by
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj tls).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
  exact h

theorem matches_collect (eq : collect m (offset tls k) n = xs) : Matches m tls k xs := by
  subst xs
  intro i hi
  have fit : i < n := by simpa [collect] using hi
  rw [getElem!_pos (collect m (offset tls k) n) i hi]
  simp [collect,offset,BitVec.ofNat_add,BitVec.add_assoc]

def Change (s t : View) (tls : Address) (off width : Nat) :=
  ∀ p, ¬region tls off width p → t p = s p

structure Progress (tls : Address) (data : ByteArray) (m s : View) (k : Nat) : Prop where
  source : Matches s tls 616 (hashed data)
  done : ∀ i < k, s (offset tls (728+i)) = (replace data)[i]!.toBitVec
  frame : Change m s tls 728 k

theorem beginCopy (source : Matches m tls 616 (hashed data)) : Progress tls data m m 0 :=
  ⟨source,fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩

theorem Progress.extend (h : Progress tls data m s k) (limit : k+n ≤ 36)
    (frame : Change s t tls (728+k) n)
    (out : ∀ i < n, t (offset tls (728+k+i)) = (replace data)[k+i]!.toBitVec) :
    Progress tls data m t (k+n) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [hashLen] at hi
    rw [frame]
    · exact h.source i (by simpa)
    · rintro ⟨j,hj,eq⟩
      have := offsetInj (by omega) (by omega) eq
      omega
  · intro i hi
    by_cases old : i < k
    · rw [frame]
      · exact h.done i old
      · rintro ⟨j,hj,eq⟩
        have := offsetInj (by omega) (by omega) eq
        omega
    · have step := out (i-k) (by omega)
      rwa [Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_not_lt old)] at step
  · intro p away
    apply Eq.trans (frame p ?_) (h.frame p ?_)
    · rintro ⟨j,hj,rfl⟩
      exact away ⟨k+j,by omega,by rw [Nat.add_assoc]⟩
    · rintro ⟨j,hj,rfl⟩
      exact away ⟨j,by omega,rfl⟩

theorem Progress.one (h : Progress tls data m s k) (limit : k < 36)
    (frame : ∀ p, p ≠ offset tls (728+k) → t p = s p)
    (out : t (offset tls (728+k)) = (replace data)[k]!.toBitVec) :
    Progress tls data m t (k+1) := by
  apply h.extend limit
  · intro p away
    exact frame p fun eq => away ⟨0,by decide,eq⟩
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact out

theorem Progress.copy (h : Progress tls data m s (4+k)) (limit : k+n ≤ 32)
    (frame : Change s t tls (732+k) n)
    (out : ∀ i < n, t (offset tls (732+k+i)) = s (offset tls (616+k+i))) :
    Progress tls data m t (4+k+n) := by
  apply h.extend (by omega)
  · rwa [← Nat.add_assoc]
  intro i hi
  rw [← Nat.add_assoc,show 728+4=732 by decide,out i hi,Nat.add_assoc 616,
    h.source _ (by rw [hashLen];omega),Nat.add_assoc 4,replace,
    getElem!_pos (header ++ hashed data) (4 + (k+i)) (by simp [header];omega), List.getElem_append_right (by simp [header])]
  simp [header,getElem!_pos (hashed data) (k+i) (show k+i < (hashed data).length by simp;omega)]

theorem finish (h : Progress tls data m s 36)
    (frame : Change s t tls 720 8) :
    Matches t tls 616 (hashed data) ∧ Matches t tls 728 (replace data) ∧ Change m t tls 720 44 := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [frame]
    · exact h.source _ hi
    · rw [hashLen] at hi
      rintro ⟨j,hj,eq⟩
      have := offsetInj (by omega) (by omega) eq
      omega
  · intro i hi
    rw [resultLen] at hi
    rw [frame]
    · exact h.done _ hi
    · rintro ⟨j,hj,eq⟩
      have := offsetInj (by omega) (by omega) eq
      omega
  · intro p away
    apply Eq.trans (frame p ?_) (h.frame p ?_)
    · rintro ⟨i,hi,rfl⟩
      exact away ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact away ⟨8+i,by omega,by rw [← Nat.add_assoc]⟩

end Quic.MessageHash

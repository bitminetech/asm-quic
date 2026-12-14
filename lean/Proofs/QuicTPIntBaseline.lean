import Expected.QuicTPIntBaseline
import Proofs.QuicTPIntReference
import Proofs.QuicTPIntLinked

namespace Quic.TPInt.Registered
open Quic.SetLossTimer.RFC9002 (First)

theorem wireSpec (i : Inputs) :
    (3 ≤ i.wire.length ∧ i.wire.length ≤ 17) ∧
    i.ref = (if i.cap.toNat < i.wire.length then .error 1 else .ok i.wire) := by
  have h := (reference_equal (UInt64.ofBitVec i.id) (UInt64.ofBitVec i.value)
    (UInt64.ofBitVec i.cap) i.idValid i.valueValid).2.2
  simp only [Inputs.ref, Inputs.wire, List.append_assoc]
  simp only [List.append_assoc] at h
  exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩

theorem wireEncode (i : Inputs) :
    encode ⟨i.id.toNat,i.idValid⟩ ⟨i.value.toNat,i.valueValid⟩ = i.wire := by
  let j : Inputs := {i with cap := 17}
  have h := (wireSpec j).2
  have le : ¬ j.cap.toNat < j.wire.length := Nat.not_lt.mpr (wireSpec j).1.2
  rw [if_neg le] at h
  unfold Inputs.ref result at h
  dsimp only at h
  split at h
  · cases h
  · exact Except.ok.inj h

theorem verify {p} (m : Model p) (link : m.linked) (total : Total m)
    (same : Public m) : Quic.Baseline.Equal (requirements m) := by
  have every : Every m := by
    intro a t h
    obtain ⟨u,o,w⟩ := total a
    exact ⟨o, First.unique w.first h ▸ w⟩
  have outcome : ∀ a t, Returned m a t → Matches m a t := by
    intro a t h
    obtain ⟨_,w⟩ := every a t h
    exact w.result
  have reference : Reference m := by
    intro a t h
    have r := outcome a t h
    refine ⟨(wireSpec _).1,?_⟩
    rw [(wireSpec _).2]
    unfold Matches at r
    dsimp only at r
    split at r <;> rename_i cond <;> simp only [cond, if_true, if_false] <;> exact r
  have sufficient : Sufficient m := by
    intro a t h cap
    have r := outcome a t h
    unfold Matches at r
    dsimp only at r
    rw [if_neg (Nat.not_lt.mpr (Nat.le_trans (wireSpec _).1.2 cap))] at r
    exact r.1
  have independent : Independent m := by
    intro a b eq t u ht hu
    have r := outcome a t ht
    have s := outcome b u hu
    refine ⟨?_,r,s⟩
    unfold Matches at r s
    rw [eq] at r
    dsimp only at r s
    split at r <;> rename_i h <;> simp only [h, if_true, if_false] at s <;> exact r.1.trans s.1.symm
  have rollback : Rollback m := by
    intro a t ht ne
    have r := outcome a t ht
    unfold Matches at r
    dsimp only at r
    split at r
    · exact r.2
    · exact (ne r.1).elim
  have costs : Costs m := by
    intro a b h t u x y l r cost
    exact congrArg cost (same a b h t u x y l r)
  exact ⟨reference,sufficient,reference,independent,rollback,⟨rollback,every⟩,
    every,every,every,every,every,every,every,⟨link,Linked.binding_equal,every⟩,
    every,every,every,⟨total,every⟩,total,same,same,same,costs,
    ⟨independent,same⟩,costs,every,⟨rollback,every⟩,every,every⟩

end Quic.TPInt.Registered

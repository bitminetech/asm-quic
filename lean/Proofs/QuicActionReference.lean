import Reference.QuicAction

namespace Quic.Action

theorem append_eq_some {extent count : Nat} {request : Request}
    (h : listHeader + count + request.size ≤ extent) :
    append extent count request = some ⟨count + request.size, listHeader + count, request⟩ :=
  if_pos h

theorem append_eq_none {extent count : Nat} {request : Request}
    (h : extent < listHeader + count + request.size) :
    append extent count request = none :=
  if_neg (Nat.not_le_of_gt h)

theorem append_capacity (extent count : Nat) (request : Request) :
    status (append extent count request) = 0 ↔ listHeader + count + request.size ≤ extent := by
  by_cases h : listHeader + count + request.size ≤ extent
  · simp [append_eq_some h, status, h]
  · simp [append_eq_none (Nat.lt_of_not_ge h), status, h]

theorem commit_valid {extent count : Nat} {request : Request} {c : Commit}
    (input : Admitted extent count request) (result : append extent count request = some c) :
    c.offset + c.request.size ≤ extent ∧ c.offset % 8 = 0 ∧ c.count % 8 = 0 ∧
      c.count + listHeader ≤ extent ∧ actionHeader ≤ c.request.size := by
  have fits : listHeader + count + request.size ≤ extent := by
    by_cases h : listHeader + count + request.size ≤ extent
    · exact h
    · rw [append_eq_none (Nat.lt_of_not_ge h)] at result
      contradiction
  rw [append_eq_some fits] at result
  cases result
  obtain ⟨_, alignedCount, min, alignedRequest⟩ := input
  refine ⟨fits, ?_, ?_, ?_, min⟩
  · simp [listHeader, Nat.add_mod, alignedCount]
  · simp [Nat.add_mod, alignedCount, alignedRequest]
  · change count + request.size + listHeader ≤ extent
    omega

theorem rollback {extent count : Nat} {request : Request}
    (h : extent < listHeader + count + request.size) (before : Nat → BitVec 8) :
    stateByte before (append extent count request) = before ∧
      ∀ i, outputByte (append extent count request) i = none := by
  rw [append_eq_none h]
  exact ⟨rfl, fun _ => rfl⟩

theorem remainingWord {extent count requestSize : BitVec 64}
    (header : listHeader + count.toNat ≤ extent.toNat) :
    let offset := count + 24
    (extent - offset).toNat < requestSize.toNat ↔
      extent.toNat < listHeader + count.toNat + requestSize.toNat := by
  have countBound : count.toNat + 24 < 2^64 := by
    have bound := extent.isLt
    unfold listHeader at header
    omega
  have offset : (count + 24#64).toNat = count.toNat + 24 := by
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt countBound]
  dsimp only
  have le : count + 24#64 ≤ extent := by
    change (count + 24#64).toNat ≤ extent.toNat
    rw [offset]
    unfold listHeader at header
    omega
  change (extent - (count + 24#64)).toNat < _ ↔ _
  have rest : (extent - (count + 24#64)).toNat = extent.toNat - (count.toNat + 24) :=
    (BitVec.toNat_sub_of_le le).trans (congrArg (extent.toNat - ·) offset)
  rw [rest]
  unfold listHeader at header ⊢
  omega

end Quic.Action

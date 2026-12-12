import Expected.QuicOnVNContract

namespace Quic.OnVN

open EthLib.Networking.Quic.Packet (versions)

private theorem versionWord (a b c d : UInt8) :
    (UInt32.ofNat (EthLib.Base.ByteOrder.ofBE [a,b,c,d]) == 1) = versionOne a b c d := by
  have polynomial : EthLib.Base.ByteOrder.ofBE [a,b,c,d] =
      256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat := by
    unfold EthLib.Base.ByteOrder.ofBE
    simp only [List.length_cons, List.length_nil, EthLib.Base.ByteOrder.ofBE.split,
      Nat.reduceAdd, EthLib.Base.ByteOrder.ofBE.go,
      EthLib.Base.ByteOrder.ofBE.horner, List.foldl_cons, List.foldl_nil]
    simp
  have ha := a.toBitVec.isLt
  have hb := b.toBitVec.isLt
  have hc := c.toBitVec.isLt
  have hd := d.toBitVec.isLt
  rw [UInt8.toNat_toBitVec] at ha hb hc hd
  rw [polynomial]
  apply Bool.eq_iff_iff.mpr
  simp only [versionOne, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    have hn := congrArg UInt32.toNat h
    have bound : 256 * (256 * (256 * a.toNat + b.toNat) + c.toNat) + d.toNat < 2^32 := by omega
    change (_ % 2^32 : Nat) = 1 at hn
    rw [Nat.mod_eq_of_lt bound] at hn
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    all_goals
      apply UInt8.toNat_inj.mp
      simp
      omega
  · rintro ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    decide

private theorem versions_spec (wire : List UInt8) :
    match versions wire with
    | .error _ => wire.length % 4 ≠ 0
    | .ok decoded => wire.length % 4 = 0 ∧
        (decoded = [] ↔ wire = []) ∧ decoded.contains 1 = containsOne wire := by
  match wire with
  | [] => simp [versions, containsOne]
  | [_] | [_,_] | [_,_,_] => simp [versions]
  | a :: b :: c :: d :: rest =>
    have ih := versions_spec rest
    rw [versions.eq_2]
    cases hd : versions rest with
    | error e =>
      rw [hd] at ih
      simp [Bind.bind, Except.bind] at *
      omega
    | ok decoded =>
      rw [hd] at ih
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
      change (rest.length + 1 + 1 + 1 + 1) % 4 = 0 ∧
        (_ ↔ _) ∧ (1 == _ || decoded.contains 1) = _
      refine ⟨by omega, by simp, ?_⟩
      rw [BEq.comm (a := 1), versionWord, ih.2.2, containsOne.eq_1]
termination_by wire.length

theorem referenceWrites_eq (wire : List UInt8) (c : Connection) :
    referenceWrites wire c =
      if abandons wire c then
        fields { c with
          state := 4
          flags := (c.flags ||| 4) &&& ~~~512
          error := 0
          reason := 7
          ptoCount := 0
          lossAt := -1
          closeAt := 0
          pingAt := -1 }
      else [] := by
  have spec := versions_spec wire
  by_cases h : c.role = 0#64 ∧ c.state = 1#64 ∧ (c.flags &&& 6144#64) = 0#64
  · cases hv : versions wire with
    | error e =>
      rw [hv] at spec
      simp [referenceWrites, reference, h, hv, abandons, properExtent, spec]
    | ok decoded =>
      rw [hv] at spec
      cases decoded with
      | nil =>
        have hnil := spec.2.1.mp rfl
        subst wire
        simp [referenceWrites, reference, h, versions, abandons, properExtent]
      | cons head tail =>
        have hnonempty : wire ≠ [] := fun e => List.cons_ne_nil _ _ (spec.2.1.mpr e)
        have hn : wire.length ≠ 0 := fun e => hnonempty (List.length_eq_zero_iff.mp e)
        have e : eligible c = true := by
          simpa [eligible, Bool.and_eq_true, beq_iff_eq, and_assoc] using h
        have len : properExtent wire.length = true := by simp [properExtent, hn, spec.1]
        cases hv1 : (head :: tail).contains 1
        · have vc : containsOne wire = false := spec.2.2.symm.trans hv1
          have noVersion : 1 ∉ head :: tail := by simpa using hv1
          simp [referenceWrites, reference, h, hv, noVersion, abandons, len, e, vc]
        · have vc : containsOne wire = true := spec.2.2.symm.trans hv1
          have yesVersion : 1 ∈ head :: tail := by simpa using hv1
          simp [referenceWrites, reference, h, hv, yesVersion, abandons, len, e, vc]
  · have he : eligible c = false := by
      simpa [eligible, Bool.and_eq_true, beq_iff_eq, and_assoc] using h
    simp [referenceWrites, reference, h, abandons, he]

end Quic.OnVN

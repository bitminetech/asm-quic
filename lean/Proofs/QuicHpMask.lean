import Expected.QuicHpMask

namespace Quic.HpMask

private theorem scratchNat (profile : Profile) (entry : PublicEntry) (layout : EntryLayout profile entry) :
    (profile.scratch entry).toNat = entry.sp.toNat - (profile.frame - profile.listOffset) := by
  have lower := layout.lower
  cases profile <;> simp [Profile.scratch, Profile.frame, Profile.listOffset, Profile.ctrStack] at *
  all_goals have := entry.sp.isLt; omega

theorem ctrLayout : CtrLayoutExpected := by
  intro profile slide entry layout
  have hs := scratchNat profile entry layout
  have lower := layout.lower
  have upper := layout.upper
  have aligned := layout.aligned
  have stack := layout.inputs.1
  have key := layout.key
  have c80 : (80 : Address).toNat = 80 := rfl
  have c40 : (40 : Address).toNat = 40 := rfl
  have below : (profile.stack entry).address.toNat =
      entry.sp.toNat - (profile.frame + profile.ctrStack) := by
    unfold Profile.stack
    have bound : profile.frame + profile.ctrStack < 2^64 := by cases profile <;> decide
    rw [BitVec.toNat_sub_of_le]
    · simp [Nat.mod_eq_of_lt bound]
    · exact BitVec.le_def.mpr (by simpa [Nat.mod_eq_of_lt bound] using lower)
  cases profile <;>
    simp only [Profile.frame, Profile.ctrStack, Profile.listOffset, Profile.stackAbove, Nat.reduceAdd,
      Nat.reduceSub, Profile.stack, Region.disjoint] at hs lower upper aligned stack below
  all_goals
    change _ ∨ _ at stack
    rw [below] at stack
    simp only [Profile.call, CtrCall.wellFormed, CtrCall.sufficient, Region.buffer, Region.disjoint,
      BitVec.toNat_add, hs, c80, c40, Nat.reduceAdd, Nat.reducePow]
    refine ⟨by decide, key, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
theorem x86Decode : X86DecodeExpected := by
  intro profile h
  rcases h with rfl | rfl | rfl <;> decide

theorem arm64Decode : ARM64DecodeExpected := by
  intro profile slide h
  rcases h with rfl | rfl | rfl
  all_goals
    have offset (x : Address) : x + 108 - x = 108 := by rw [BitVec.add_comm x, BitVec.add_sub_cancel]
    refine ⟨by decide, by decide, ?_, by decide⟩
    simp only [ARM64.program, Arm64.Program.fetch, Arm64.Program.externAt?, Arm64.Program.hookAtOff?,
      Arm64.Program.ofWords, List.findSome?_nil, offset]
    rfl

end Quic.HpMask

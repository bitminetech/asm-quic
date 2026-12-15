import Expected.QuicSetLossTimerRFCArtifact

namespace Quic.SetLossTimer.RFC9002.Artifact
open Quic.SetLossTimer.Linked (callOffset)

private theorem valid (p : Quic.PTOPeriod.Linked.Profile) :
    (incoming p ++ nested p).all (validEncoding p) = true := by
  cases p <;> decide +kernel

theorem placements : PlacementsExpected := by
  intro p slide s member
  have encoding := List.all_eq_true.mp (valid p) s member
  simp only [validEncoding, Bool.and_eq_true, beq_iff_eq] at encoding
  obtain ⟨width, displacement⟩ := encoding
  simp only [returnPC, callPC, destination]
  refine ⟨?_, by rw [width]⟩
  cases eq : callOffset p s.call with
  | none => simp [eq] at displacement
  | some offset =>
    simp only [eq, Option.map_some, Option.some.injEq] at displacement ⊢
    rw [BitVec.add_assoc, displacement]

end Quic.SetLossTimer.RFC9002.Artifact

import Reference.QuicInstallKeys
import Proofs.QuicDeriveKeysReference

namespace Quic.InstallKeys

theorem size (x : Input) (d : Direction) : (material x d).length = 48 :=
  Quic.DeriveKeys.length _

theorem extent (x : Input) : (reference x).keys.length = 96 ∧
    (reference x).spaceOffset + 368 ≤ 344 + 496 * 3 := by
  refine ⟨by simp [reference,size],?_⟩
  change Quic.Space.offset x.space + 368 ≤ _
  cases x.space <;> decide

theorem flags (x : Input) : (reference x).flags &&& 3 = 3 ∧
    (reference x).flags &&& ~~~3 = x.flags &&& ~~~3 := by
  suffices ∀ m : BitVec 64, (x.flags ||| m) &&& m = m ∧
      (x.flags ||| m) &&& ~~~m = x.flags &&& ~~~m from this 3
  intro m
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,hi,decide_true] <;>
    cases x.flags.getLsbD i <;> cases m.getLsbD i <;> rfl

#print axioms flags
end Quic.InstallKeys

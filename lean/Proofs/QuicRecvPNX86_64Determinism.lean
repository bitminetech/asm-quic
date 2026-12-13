import Expected.QuicRecvPNX86_64

namespace Quic.RecvPN.X86_64

open Quic.Put24.Contract (Load)

/-- Determinism covers decoded instructions, observations, and helper calls. -/
theorem deterministic {os : OS} {l : Load os.profile} {s t u}
    {a b : List Access} {c d : List Call}
    (first : Executes l s a c t) (second : Executes l s b d u) :
    a = b ∧ c = d ∧ t = u := by
  induction first generalizing u b d with
  | done _ ret =>
    cases second with
    | done => exact ⟨rfl, rfl, rfl⟩
    | next _ notRet => exact (notRet ret).elim
  | next _ notRet fetch1 _ ih =>
    cases second with
    | done _ ret => exact (notRet ret).elim
    | next _ _ fetch2 tail =>
      rw [fetch1] at fetch2
      cases fetch2
      obtain ⟨rfl, rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl, rfl⟩

end Quic.RecvPN.X86_64

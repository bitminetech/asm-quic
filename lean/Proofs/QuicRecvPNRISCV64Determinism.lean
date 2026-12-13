import Expected.QuicRecvPNRISCV64

namespace Quic.RecvPN.RISCV64

open LeanRV64D
open Quic.Put24.Contract (Load)

/-- The same initial Sail state determines the whole first-return execution. -/
theorem deterministic {l : Load .linuxRV} {g : Guest} {s t u}
    {a b : List Access} {c d : List Call}
    (first : Executes l g s a c t) (second : Executes l g s b d u) :
    a = b ∧ c = d ∧ t = u := by
  induction first generalizing u b d with
  | done _ ret =>
    cases second with
    | done => exact ⟨rfl, rfl, rfl⟩
    | next pc _ notRet =>
      rw [ret] at pc
      exact (notRet (Option.some.inj pc).symm).elim
  | next pc _ notRet fetched _ ih =>
    cases second with
    | done _ ret =>
      rw [ret] at pc
      exact (notRet (Option.some.inj pc).symm).elim
    | next _ _ _ fetched' tail =>
      rw [fetched] at fetched'
      cases fetched'
      obtain ⟨rfl, rfl, rfl⟩ := ih tail
      exact ⟨rfl, rfl, rfl⟩

end Quic.RecvPN.RISCV64

import Expected.QuicSetLossTimerRFCSelection
import Proofs.QuicSetLossTimerArithmetic

namespace Quic.SetLossTimer.RFC9002

private theorem minimumUnset (a b : Word) : earlier a b = unset ↔ a = unset ∧ b = unset := by
  have maxNat : unset.toNat = 2 ^ 64 - 1 := by decide
  unfold earlier
  split
  · rename_i order
    have aNe : a ≠ unset := by
      intro h
      rw [h, maxNat] at order
      omega
    simp [aNe]
  · rename_i order
    constructor
    · intro bEq
      have aEq : a = unset := by
        apply BitVec.eq_of_toNat_eq
        rw [bEq, maxNat] at order
        omega
      exact ⟨aEq, bEq⟩
    · exact And.right

private theorem deadlineArmed (r : Recovery) (space : Space) (origin : Word) :
    probeDeadline r space origin ≠ unset := by
  intro h
  have bound := deadline_lt_unset origin (duration r space)
  change (probeDeadline r space origin).toNat < unset.toNat at bound
  rw [h] at bound
  exact (Nat.lt_irrefl _) bound

private theorem flightUnset (r : Recovery) (space : Space) :
    flightDeadline r space = unset ↔
      (r.space space).inFlight = 0 ∨ (space = .application ∧ r.confirmed = false) := by
  unfold flightDeadline
  dsimp only
  split
  · simp_all
  · simp_all [deadlineArmed]

theorem scanSelection_equal : SelectionExpected := by
  intro i
  let r := i.recovery
  have noProbe (h : noFlight r) : probeMinimum r = unset := by
    unfold probeMinimum
    simp only [minimumUnset, flightUnset]
    exact ⟨Or.inl h.2.2, Or.inl h.2.1, Or.inl h.1⟩
  have requiresNoFlight :
      probeMinimum r = unset ∧ (r.space .application).inFlight = 0 → noFlight r := by
    intro h
    obtain ⟨_, hs, init⟩ := (by
      simpa only [probeMinimum, minimumUnset, flightUnset] using h.1 :
      _ ∧ _ ∧ _)
    have hhs : (r.space .handshake).inFlight = 0 := by simpa using hs
    have hinit : (r.space .initial).inFlight = 0 := by simpa using init
    exact ⟨hinit, hhs, h.2⟩
  change (if lossMinimum r ≠ unset ∨ 3 ≤ r.state.toNat then lossMinimum r
      else if amplificationBlocked i then unset
      else if probeMinimum r = unset ∧ (r.space .application).inFlight = 0 ∧
          ¬peerCompletedValidation i then probeDeadline r .initial r.now else probeMinimum r) =
    (if lossMinimum r ≠ unset ∨ 3 ≤ r.state.toNat then lossMinimum r
      else if amplificationBlocked i then unset
      else if noFlight r then
        if peerCompletedValidation i then unset else probeDeadline r .initial r.now
      else probeMinimum r)
  split
  · rfl
  split
  · rfl
  by_cases empty : noFlight r
  · simp [empty, noProbe empty, empty.2.2]
  · have noFallback : ¬(probeMinimum r = unset ∧ (r.space .application).inFlight = 0 ∧
        ¬peerCompletedValidation i) := fun h => empty (requiresNoFlight ⟨h.1, h.2.1⟩)
    rw [if_neg empty, if_neg noFallback]

end Quic.SetLossTimer.RFC9002

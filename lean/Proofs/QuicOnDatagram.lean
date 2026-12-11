import Expected.QuicOnDatagram
import Models.QuicOnDatagramCredit

namespace Quic.OnDatagram

theorem receiveTransition : ReceiveTransition := by
  intro r
  cases h : r.firstMatch with
  | none => simp [requestsRetiming, h]
  | some before =>
    cases hs : before.server <;> cases hv : before.validated <;>
      cases ha : r.validatedAfterPackets <;>
      simp [requestsRetiming, h, blocked, hs, hv, ha, Nat.not_lt, and_assoc]

theorem receiveAttribution : ReceiveAttribution := by
  intro r n
  cases h : r.firstMatch with
  | none => simp [creditedBytes, h]
  | some a => simp [creditedBytes, h, eq_comm]

theorem borrowCreditExact : WidenedCredit borrowCredit := by
  intro received sent
  simp only [borrowCredit, decide_eq_true_eq, maxDatagram, limbBase]
  split <;> omega

theorem branchCreditExact : WidenedCredit branchCredit := by
  intro received sent
  simp only [branchCredit, decide_eq_true_eq, maxDatagram, limbBase]
  omega

#print axioms receiveTransition
#print axioms receiveAttribution
#print axioms borrowCreditExact
#print axioms branchCreditExact

end Quic.OnDatagram

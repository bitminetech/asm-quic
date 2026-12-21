import Proofs.QuicOnAckDecision
import Proofs.QuicOnAckReference

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt wordWritten)

variable {b : Buffers} {q : Request} {k : SpaceID} {m : Bytes}

def optional (w : Address) : Option Nat := if w = -1 then none else some w.toNat

theorem decisionKeep :
    decision b q k m = .keep ↔ prior b m k ≠ -1 ∧
      (largest b m).toNat ≤ (prior b m k).toNat := by
  unfold decision
  split <;> rename_i c
  · split <;> simp_all
  · simp only [c,ne_eq,not_true_eq_false,false_and]
    split <;> first | decide | skip
    split <;> first | decide | skip
    split <;> decide

theorem decisionFlag :
    (decision b q k m).flags = 8 ↔ prior b m k = -1 ∧ q.space = 1 ∧
      wordAt m (b.connection+16) = 0 ∧ wordAt m (b.connection+72) &&& 8 = 0 := by
  unfold decision
  split <;> rename_i c
  · split <;> simp only [Decision.flags] <;> grind
  · split <;> rename_i sp
    · simp only [Decision.flags];grind
    split <;> rename_i role
    · simp only [Decision.flags];grind
    split <;> simp only [Decision.flags] <;> grind

theorem decisionLargest (prev : State)
    (old : prev.largestAcked q.space.toNat = optional (prior b m k))
    (bounded : (largest b m).toNat < 2^62) :
    optional (prior b ((decision b q k m).update b m k) k) =
      (prev.advanceLargest q.space.toNat (largest b m).toNat).largestAcked q.space.toNat := by
  have valid : largest b m ≠ -1 := by
    intro eq
    rw [eq] at bounded
    exact absurd bounded (by decide)
  simp only [State.advanceLargest,if_true,old,Decision.update]
  split <;> rename_i h
  · obtain ⟨known,le⟩ := decisionKeep.mp h
    simp only [optional,if_neg known,Option.getD_some,Nat.max_eq_left le]
  · have fresh : prior b (saveLargest b m k) k = largest b m := wordWritten _ _ _
    rw [fresh]
    by_cases known : prior b m k = -1
    · simp only [optional,if_neg valid,if_pos known,Option.getD_none,Nat.zero_max]
    have lt : (prior b m k).toNat < (largest b m).toNat :=
      Nat.lt_of_not_ge (fun le => h (decisionKeep.mpr ⟨known,le⟩))
    simp only [optional,if_neg known,if_neg valid,Option.getD_some,Nat.max_eq_right (Nat.le_of_lt lt)]

theorem decisionValidation (prev : State)
    (old : prev.largestAcked q.space.toNat = optional (prior b m k))
    (role : prev.isServer = decide (wordAt m (b.connection+16) ≠ 0))
    (confirmed : prev.handshakeConfirmed = decide (wordAt m (b.connection+72) &&& 8 ≠ 0)) :
    (decision b q k m).flags = 8 ↔ prev.peerCompletedAddressValidation = false ∧
      (prev.advanceLargest q.space.toNat (largest b m).toNat).peerCompletedAddressValidation = true := by
  rw [decisionFlag]
  by_cases space : q.space = 1
  · have sp : q.space.toNat = 1 := by rw [space];rfl
    rw [sp] at old ⊢
    by_cases c : prior b m k = -1 <;>
      simp [space,State.peerCompletedAddressValidation,State.advanceLargest,old,optional,c,role,confirmed]
    all_goals simp [and_assoc, and_left_comm, and_comm]
  · have sp : 1 ≠ q.space.toNat := fun eq => space (BitVec.eq_of_toNat_eq eq.symm)
    have same : (prev.advanceLargest q.space.toNat (largest b m).toNat).peerCompletedAddressValidation =
        prev.peerCompletedAddressValidation := by
      simp [State.peerCompletedAddressValidation,State.advanceLargest,sp]
    rw [same]
    cases prev.peerCompletedAddressValidation <;> grind

end Quic.OnAck.Registered

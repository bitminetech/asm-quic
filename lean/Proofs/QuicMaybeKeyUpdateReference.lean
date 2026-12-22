import Reference.QuicMaybeKeyUpdate
import Proofs.QuicKeyUpdateReference

namespace Quic.MaybeKeyUpdate

theorem skipped (g : Gate) (c : Clock) (x : Quic.KeyUpdate.Input) :
    reference g c x = none ↔ ¬due g := by
  unfold reference
  split <;> simp_all

theorem started (g : Gate) (c : Clock) (x : Quic.KeyUpdate.Input) (d : due g) :
    reference g c x = some ⟨Quic.KeyUpdate.reference x,
      ⟨c.nextPN,Quic.PhaseStart.deadline c.now c.smooth c.variance c.maxDelay c.count⟩⟩ :=
  if_pos d

theorem notAcknowledged (g : Gate) (h : g.largest = -1 ∨ g.first = -1) : ¬due g := by
  rintro ⟨_,_,_,_,someAck,bound⟩
  rcases h with h|h
  · exact someAck h
  rw [h] at bound
  apply someAck
  apply BitVec.eq_of_toNat_eq
  change 18446744073709551615 ≤ g.largest.toNat at bound
  change g.largest.toNat = 18446744073709551615
  omega

theorem decisionWitness (cfg : Word) :
    due ⟨2,8,-1,cfg,threshold cfg,0,0⟩ ∧ ¬ due ⟨2,8,-1,cfg,threshold cfg,-1,0⟩ :=
  ⟨⟨rfl,by change (8#64 &&& 8#64) ≠ 0;decide,rfl,Nat.le_refl _,by change 0#64 ≠ -1;decide,Nat.le_refl _⟩,notAcknowledged _ (.inl rfl)⟩

end Quic.MaybeKeyUpdate

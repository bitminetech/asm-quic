import Reference.QuicOnAckRecords
import Proofs.QuicRingTidyByteBridge

namespace Quic.OnAck.Receipt

theorem mask_eq (w : Word) (i : Nat) (ok : i < 40) :
    (w &&& BitVec.twoPow 64 (24+i) != 0) = RecordGone.flag w.toNat i := by
  rw [RingTidy.mask_bit w _ (by omega),BitVec.getLsbD]
  apply Bool.eq_iff_iff.mpr
  simp [RecordGone.flag,Nat.testBit_eq_decide_div_mod_eq]

theorem live (r : Receipt) : (r.info &&& 16777216 != 0) = r.occupied :=
  mask_eq _ 0 (by decide)

theorem flying (r : Receipt) : (r.info &&& 67108864 != 0) = r.packet.packet.inFlight :=
  mask_eq _ 2 (by decide)

theorem solicits (r : Receipt) : ((r.info >>> 24) &&& 2 != 0) = r.packet.packet.ackEliciting := by
  refine (RingTidy.mask_bit (r.info >>> (24 : Nat)) 1 (by decide)).trans ?_
  rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD]
  apply Bool.eq_iff_iff.mpr
  simp [packet,RecordGone.flag,Nat.testBit_eq_decide_div_mod_eq]

theorem packetSpace_eq (r : Receipt) : r.packetSpace.toNat = r.packet.packet.space := by
  rw [packetSpace,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change (r.info.toNat / 2^16) &&& (2^8 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod];rfl

theorem newly_eq (r : Receipt) (sp delay : Word) (rs : List Range) :
    r.newly sp rs = (r.occupied &&
      (Ack.mk sp.toNat rs delay).covers r.packet.packet.space r.packet.packet.number) := by
  rw [← r.live,Ack.covers,← r.packetSpace_eq]
  change _ = (_ && ((sp.toNat == r.packetSpace.toNat) && rs.any (·.contains r.number.toNat)))
  apply Bool.eq_iff_iff.mpr
  simp only [newly, Bool.and_eq_true,bne_iff_ne,beq_iff_eq,BitVec.toNat_inj]
  split <;> simp_all
  intro _ _ _
  exact eq_comm

theorem newly_filter (rows : List Receipt) (sp delay : Word) (rs : List Range) :
    (rows.filter (fun r => r.newly sp rs)).map packet =
      ((rows.filter occupied).map packet).filter (fun p =>
        (Ack.mk sp.toNat rs delay).covers p.packet.space p.packet.number) := by
  rw [List.filter_map,List.filter_filter]
  congr 2
  funext r
  rw [newly_eq r sp delay rs,Bool.and_comm];rfl

end Quic.OnAck.Receipt

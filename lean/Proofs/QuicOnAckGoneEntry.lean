import Proofs.QuicOnAckGoneNode

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.DetectLoss.Registered (Ring)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt)
open Quic.Put24.Contract (Profile)
open Quic.RecordGone (readLE Inside)

set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

structure LiveRow (row : Receipt) : Prop where
  live : row.occupied = true
  space : RecordGone.packetSpace row.info.toNat < 3
  frames : RecordGone.frameCount row.info.toNat ≤ 6

theorem frameBits (w : Address) :
    RecordGone.frameCount w.toNat = ((w >>> 32) &&& 255).toNat := by
  rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change _ = (w.toNat / 2^32) &&& (2^8 - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod];rfl

theorem LiveRow.marked {row : Receipt} (h : LiveRow row) :
    RecordGone.flag row.markedInfo.toNat 0 = true ∧
    RecordGone.packetSpace row.markedInfo.toNat < 3 ∧
    RecordGone.frameCount row.markedInfo.toNat ≤ 6 := by
  have live := row.live.trans h.live
  have space : row.packetSpace.toNat < 3 := row.packetSpace_eq ▸ h.space
  have frames := h.frames
  rw [frameBits] at frames
  have bits (w : Address) : RecordGone.packetSpace w.toNat = ((w >>> 16) &&& 255).toNat :=
    (Receipt.packetSpace_eq ⟨0,0,w⟩).symm
  rw [← Receipt.mask_eq _ 0 (by decide),bits,frameBits]
  change (row.markedInfo &&& 16777216 != 0) = true ∧ _
  unfold Receipt.markedInfo
  split
  · exact ⟨live,space,frames⟩
  simp only [BitVec.ushiftRight_or_distrib,BitVec.and_or_distrib_right]
  change (row.info &&& 16777216 ||| 0#64 != 0) = true ∧
    ((row.info >>> 16) &&& 255 ||| 0#64).toNat < 3 ∧
    ((row.info >>> 32) &&& 255 ||| 0#64).toNat ≤ 6
  rw [BitVec.or_zero,BitVec.or_zero,BitVec.or_zero]
  exact ⟨live,space,frames⟩

structure Retirement (b : Buffers) (m : Bytes) (r : Ring) (n i : Nat) (row : Receipt) : Prop where
  node : NodeTable b m
  ring : RingView b m r n
  index : i < n
  live : LiveRow row
  info : wordAt m (slotPtr b r i+16) = row.markedInfo

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
  {r : Ring} {i n : Nat} {row : Receipt}

theorem Retirement.entry (h : Retirement b m r n i row) (g : Geometry p b)
    (bank : Installed p b m t (goneSlots p b (BitVec.ofNat 64 (r.slot i)) slots)) :
    RecordGone.Entry (arenaBytes b t) (RecordGone.Registered.requestBytes t (goneBuffers p b)) b.extent := by
  have view := h.ring
  have ok := h.index
  have node := bank.node g h.node
  have pos := view.position g ok
  have slot := view.inside ok
  have after := view.afterConn (by omega)
  have start := view.start (by omega)
  obtain ⟨req,yes⟩ := bank.request g
  rw [pos] at req
  have info : readLE (arenaBytes b t) (r.slot i+16) 8 = row.markedInfo.toNat := by
    have fit : r.slot i+16+8 ≤ b.extent := by have := slot.2;omega
    rw [bank.relativeRead g fit,arenaWord g _ fit,BitVec.ofNat_add,← BitVec.add_assoc]
    exact congrArg BitVec.toNat h.info
  unfold RecordGone.Entry
  rw [req]
  dsimp only [RecordGone.info]
  rw [(bank.nodeField g 2192 (by decide)).trans view.base,
      (bank.nodeField g 2200 (by decide)).trans view.cap,
      (bank.nodeField g 2208 (by decide)).trans view.head,
      (bank.nodeField g 2216 (by decide)).trans view.size,info]
  have := g.conn
  have := g.fixed
  exact ⟨node.size,⟨by decide,by omega⟩,node.table,⟨g.connAlign,g.conn⟩,node.index,node.live,
    ⟨view.aligned,view.fits⟩,slot,by omega,by omega,start,view.bounded,⟨i,ok,rfl⟩,
    .inl after,by omega,h.live.marked⟩

end Quic.OnAck.Registered

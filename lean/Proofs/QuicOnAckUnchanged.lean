import Proofs.QuicOnAckKeepFrames
import Proofs.QuicDetectLossBounds

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (subvalid written)

set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

variable {p : Profile} {b : Buffers} {r : Ring} {i j n k : Nat} {row : Receipt}
  {m u : Bytes} {q : Request} {rs : List Range}

theorem RingView.positionBounds (view : RingView b m r n) (ok : i < n) :
    r.base ≤ r.slot i ∧ r.slot i+128 ≤ r.trailer := by
  have := view.bounded
  have := Nat.mod_lt (r.head+i) (show 0 < r.capacity by omega)
  unfold Ring.slot Ring.trailer
  constructor <;> omega

theorem RingView.distinct (view : RingView b m r n) (lt : i < k) (ok : k < n) :
    r.slot i+128 ≤ r.slot k ∨ r.slot k+128 ≤ r.slot i := by
  have := view.bounded
  have ne : (r.head+i)%r.capacity ≠ (r.head+k)%r.capacity :=
    fun same => (Nat.ne_of_lt lt) (DetectLoss.ringIndexInjective _ _ i k
      (view.start (by omega)) (by omega) (by omega) same)
  unfold Ring.slot
  omega

def NotAccounted (b : Buffers) (j : Nat) :=
  (j < b.conn+2224 ∨ b.conn+2232 ≤ j) ∧
  ∀ space, let offset := b.conn+RecordGone.spaceOffset space+488
           j < offset ∨ offset+8 ≤ j

theorem markSlotOutside (g : Geometry p b) (view : RingView b m r n) (ok : i < n)
    (apart : j < r.slot i+16 ∨ r.slot i+24 ≤ j) :
    arenaBytes b (markSlot b r i row m) j = arenaBytes b m j := by
  have addr : (slotPtr b r i+16).toNat = b.arena.toNat+r.slot i+16 := by
    have start : (slotPtr b r i).toNat = b.arena.toNat+r.slot i :=
      offset_nat g.state (view.inside ok).2 (by decide)
    rw [← start]
    exact offset_nat (subvalid g.state (view.block g ok).span) (d := 16) (w := 8)
      (show 16+8 ≤ 24 by decide) (by decide)
  have no : ¬ ((slotPtr b r i+16).toNat ≤ b.arena.toNat+j ∧
      b.arena.toNat+j < (slotPtr b r i+16).toNat+8) := by omega
  unfold markSlot batchMark
  split
  · rfl
  simp only [arenaBytes,written,Quic.HeapAlloc.Write.apply,no,if_false]

structure Enabled (b : Buffers) (q : Request) (rs : List Range) (r : Ring)
    (n i : Nat) (row : Receipt) (m : Bytes) : Prop extends ReadySlot b q rs r n i row m where
  rights : row.newly q.space rs → Nonempty (FrameRights b r i (markSlot b r i row m))

theorem Visit.preserve (h : Visit b q rs r i row m u) (g : Geometry p b)
    (ready : Enabled b q rs r n i row m)
    (hi : j < b.extent) (hit : RecoveryByte b r j) (fixed : NotAccounted b j)
    (apart : j < r.slot i+16 ∨ r.slot i+24 ≤ j) : arenaBytes b u j = arenaBytes b m j := by
  unfold Visit at h
  split at h
  next yes =>
    obtain ⟨_,_,done⟩ := h
    have data := prepareRetirement g ready.node ready.view ready.index ready.data (ready.live yes)
    obtain ⟨supply⟩ := ready.rights yes
    obtain ⟨initial,eq,account⟩ := done.accounting supply data g
    rw [account j hi hit,RecordGone.account_preserves _ _ _ apart fixed.1 (fixed.2 _),eq j hi]
    exact markSlotOutside g ready.view ready.index apart
  rw [h]

theorem NotAccounted.early (lo : j < b.conn+72 ∨ b.conn+2192 ≤ j ∧ j < b.conn+2224) :
    NotAccounted b j := by
  refine ⟨.inl (by omega),?_⟩
  intro space
  have := DetectLoss.Registered.space_end space
  dsimp only
  omega

theorem NotAccounted.later (lo : b.conn+2520 ≤ j) : NotAccounted b j := by
  refine ⟨.inr (by omega),?_⟩
  intro space
  have := DetectLoss.Registered.space_end space
  dsimp only
  omega

end Quic.OnAck.Registered

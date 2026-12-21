import Proofs.QuicOnAckUnchanged
import Proofs.QuicOnAckScanFacts

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.Baseline (Address)

set_option maxHeartbeats 1600000
set_option maxRecDepth 24000

variable {p : Profile} {b : Buffers} {r : Ring} {i j n k : Nat} {row next : Receipt}
  {m u : Bytes} {q : Request} {rs : List Range}

theorem Visit.node (h : Visit b q rs r i row m u) (g : Geometry p b)
    (ready : Enabled b q rs r n i row m) : NodeTable b u := by
  have lt := ready.index
  have := ready.view.afterConn (by omega)
  have := (ready.view.positionBounds lt).1
  have := g.conn
  have := g.fixed
  have earlier (d : Nat) (fit : d+8 ≤ 928) :
      RecordGone.readLE (arenaBytes b u) d 8 = RecordGone.readLE (arenaBytes b m) d 8 :=
    StreamDropRx.readLE_agree fun j hj =>
      h.preserve g ready (by omega) (.inl (by omega)) (.early (.inl (by omega))) (.inl (by omega))
  refine ⟨(earlier 0 (by decide)).trans ready.node.size,?_,?_,?_⟩
  · rw [earlier 912 (by decide),earlier 920 (by decide)];exact ready.node.table
  · rw [earlier 912 (by decide),earlier 920 (by decide)];exact ready.node.index
  refine Eq.trans ?_ ready.node.live
  exact StreamDropRx.readLE_agree fun j hj => h.preserve g ready (by omega)
    (.inr (.inl ⟨by omega,by omega⟩)) (.early (.inl (by omega))) (.inl (by omega))

theorem Visit.view (h : Visit b q rs r i row m u) (g : Geometry p b)
    (ready : Enabled b q rs r n i row m) : RingView b u r n := by
  have lt := ready.index
  have := ready.view.afterConn (by omega)
  have := (ready.view.positionBounds lt).1
  have := g.conn
  exact ringTransport g ready.view fun j lo hi => h.preserve g ready (by omega)
    (.inr (.inl ⟨by omega,by omega⟩)) (.early (.inr ⟨lo,hi⟩)) (.inl (by omega))

theorem rowWord (g : Geometry p b) (view : RingView b m r n) (ok : k < n)
    (d : Nat) (fit : d+8 ≤ 128)
    (keep : ∀ j, r.slot k ≤ j → j < r.slot k+128 → arenaBytes b u j = arenaBytes b m j) :
    wordAt u (slotPtr b r k + BitVec.ofNat 64 d) =
      wordAt m (slotPtr b r k + BitVec.ofNat 64 d) := by
  have bound : r.slot k+d+8 ≤ b.extent := by have := (view.inside ok).2;omega
  have eq : RecordGone.readLE (arenaBytes b u) (r.slot k+d) 8 =
      RecordGone.readLE (arenaBytes b m) (r.slot k+d) 8 :=
    StreamDropRx.readLE_agree fun j hj => keep _ (by omega) (by omega)
  rw [arenaWord g _ bound,arenaWord g _ bound,BitVec.ofNat_add,← BitVec.add_assoc] at eq
  exact BitVec.toNat_inj.mp eq

theorem Visit.future (h : Visit b q rs r i row m u) (g : Geometry p b)
    (ready : Enabled b q rs r n i row m) (lt : i < k) (ok : k < n)
    (data : RowData b m (slotPtr b r k) next) : RowData b u (slotPtr b r k) next := by
  have view := ready.view
  have := view.afterConn (by omega)
  have := (view.inside ok).2
  have := view.distinct lt ok
  obtain ⟨lo,hi⟩ := view.positionBounds ok
  have keep (j : Nat) (start : r.slot k ≤ j) (stop : j < r.slot k+128) :
      arenaBytes b u j = arenaBytes b m j :=
    h.preserve g ready (by omega) (.inr (.inr (.inl ⟨by omega,by omega⟩)))
      (.later (by omega)) (by omega)
  have head := rowWord g view ok 0 (by decide) keep
  simp only [BitVec.add_zero] at head
  exact ⟨data.toBlock24,head.trans data.number,(rowWord g view ok 8 (by decide) keep).trans data.time,
    (rowWord g view ok 16 (by decide) keep).trans data.info⟩

end Quic.OnAck.Registered

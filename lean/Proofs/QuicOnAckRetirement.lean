import Proofs.QuicOnAckOverlay
import Proofs.QuicOnAckFixedRanges

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.DetectLoss.Registered (Ring)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written subvalid)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.RecordGone (readLE)

variable {p : Profile} {b : Buffers} {m u : Bytes} {r : Ring} {i n : Nat}
  {q : Request} {row : Receipt} {rs : List Range}

def FixedHeader (b : Buffers) (m u : Bytes) :=
  ∀ j < b.conn+2520, arenaBytes b u j = arenaBytes b m j

theorem FixedHeader.node (h : FixedHeader b m u) (_g : Geometry p b)
    (data : NodeTable b m) : NodeTable b u := by
  have earlier (d w : Nat) (fit : d+w ≤ b.conn+2520) :
      readLE (arenaBytes b u) d w = readLE (arenaBytes b m) d w :=
    Quic.StreamDropRx.readLE_agree fun j hj => h _ (by omega)
  refine ⟨(earlier 0 8 (by omega)).trans data.size,?_,?_,(earlier _ _ (by omega)).trans data.live⟩
  · rw [earlier 912 8 (by omega),earlier 920 8 (by omega)];exact data.table
  · rw [earlier 912 8 (by omega),earlier 920 8 (by omega)];exact data.index

theorem ringTransport (g : Geometry p b) (view : RingView b m r n)
    (eq : ∀ j, b.conn+2192 ≤ j → j < b.conn+2224 → arenaBytes b u j = arenaBytes b m j) :
    RingView b u r n := by
  have field (d : Nat) (lower : 2192 ≤ d) (upper : d+8 ≤ 2224) :
      (wordAt u (b.connection+BitVec.ofNat 64 d)).toNat =
      (wordAt m (b.connection+BitVec.ofNat 64 d)).toNat := by
    rw [← (Installed.start p b u).nodeField g d (by omega),
        ← (Installed.start p b m).nodeField g d (by omega)]
    exact Quic.StreamDropRx.readLE_agree fun j hj => eq _ (by omega) (by omega)
  exact ⟨(field 2192 (by decide) (by decide)).trans view.base,
    (field 2200 (by decide) (by decide)).trans view.cap,
    (field 2208 (by decide) (by decide)).trans view.head,
    (field 2216 (by decide) (by decide)).trans view.size,
    view.bounded,view.limit,view.start,view.aligned,view.afterConn,view.fits⟩

theorem markFixed (g : Geometry p b) (view : RingView b m r n) (ok : i < n) :
    FixedHeader b m (batchMark m (slotPtr b r i) row) := by
  have after := view.afterConn (by omega)
  have later : b.conn + 2520 ≤ r.slot i := Nat.le_trans after (Nat.le_add_right _ _)
  have addr : (slotPtr b r i+16).toNat = b.arena.toNat + r.slot i + 16 := by
    have span := view.block g ok
    have start : (slotPtr b r i).toNat = b.arena.toNat + r.slot i :=
      offset_nat g.state (view.inside ok).2 (by decide)
    exact (offset_nat (subvalid g.state span.span) (d := 16) (w := 8) (show 16+8 ≤ 24 by decide) (by decide)).trans
      (congrArg (· + 16) start)
  intro j hj
  unfold batchMark
  split
  · rfl
  have no : ¬ ((slotPtr b r i+16).toNat ≤ b.arena.toNat+j ∧
      b.arena.toNat+j < (slotPtr b r i+16).toNat+8) := by omega
  simp only [arenaBytes,written,Quic.HeapAlloc.Write.apply,no,if_false]

theorem prepareRetirement (g : Geometry p b) (node : NodeTable b m)
    (view : RingView b m r n) (ok : i < n)
    (data : RowData b m (slotPtr b r i) row) (live : LiveRow row) :
    Retirement b (batchMark m (slotPtr b r i) row) r n i row := by
  have fixed := markFixed (row := row) g view ok
  exact ⟨fixed.node g node,ringTransport g view (fun j _ hi => fixed j (by omega)),
    ok,live,batchMark_info data⟩

theorem afterRetirement (g : Geometry p b) (data : RowData b m (slotPtr b r i) row)
    (ranges : Ranges b q m 0 rs) (fit : 16 ≤ b.rangeExtent) (t : Bytes) :
    let final := overlay b (batchMark m (slotPtr b r i) row) t
    Ranges b q final 0 rs ∧ largest b final = largest b m := by
  have same (v : Address) (hv : b.pairs.Contains v) :
      overlay b (batchMark m (slotPtr b r i) row) t v.toNat = m v.toNat := by
    rw [overlayOutside _ _ (g.protectedRead (r := b.pairs) (by simp) hv).1]
    unfold batchMark
    split
    · rfl
    exact writtenPairs g (data.hit g (d := 16) (by decide)) _ _ v hv
  exact ⟨ranges.agree g same,sameWord g.pairs (g.rangeHit (d := 8) fit) same⟩

end Quic.OnAck.Registered

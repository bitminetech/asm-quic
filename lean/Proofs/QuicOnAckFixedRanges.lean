import Proofs.QuicOnAckRows

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written submem)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m u : Bytes} {v w : Address} {row : Receipt}
    {q : Request} {i : Nat} {rs : List Range}

theorem Ranges.agree (g : Geometry p b) (h : Ranges b q m i rs)
    (same : ∀ x, b.pairs.Contains x → u x.toNat = m x.toNat) :
    Ranges b q u i rs := by
  induction h with
  | nil last => exact .nil last
  | cons data _ ih =>
    exact .cons ⟨data.fit,by rw [sameWord g.pairs (data.left g) same,data.low],
      by rw [sameWord g.pairs (data.right g) same,data.high]⟩ ih

theorem writtenPairs (g : Geometry p b) (hit : inside b.state v 8) (m : Bytes) (w : Address)
    (x : Address) (hx : b.pairs.Contains x) : written m v w x.toNat = m x.toNat := by
  have no : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) :=
    fun mem => (g.protectedRead (r := b.pairs) (by simp) hx).1 (submem hit mem)
  simp only [written,Quic.HeapAlloc.Write.apply,no,if_false]

theorem afterVisit (g : Geometry p b) (data : RowData b m v row) (ranges : Ranges b q m 0 rs)
    (fit : 16 ≤ b.rangeExtent) :
    Ranges b q (updateRow m v row q.space rs) 0 rs ∧
      largest b (updateRow m v row q.space rs) = largest b m := by
  unfold updateRow
  split
  · have same := writtenPairs g (data.hit g (d := 16) (by decide)) m (row.info ||| 4)
    exact ⟨ranges.agree g same,sameWord g.pairs (g.rangeHit (d := 8) fit) same⟩
  exact ⟨ranges,rfl⟩

theorem afterDecision (g : Geometry p b) (k : SpaceID) (d : Decision) (ranges : Ranges b q m 0 rs)
    (fit : 16 ≤ b.rangeExtent) :
    Ranges b q (d.update b m k) 0 rs ∧ largest b (d.update b m k) = largest b m := by
  unfold Decision.update
  split
  · exact ⟨ranges,rfl⟩
  have same := writtenPairs g (g.priorHit k) m (largest b m)
  exact ⟨ranges.agree g same,sameWord g.pairs (g.rangeHit (d := 8) fit) same⟩

end Quic.OnAck.Registered

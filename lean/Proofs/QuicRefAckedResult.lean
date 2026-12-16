import Proofs.QuicRefAckedStage

namespace Quic.StreamAcked.Registered
open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.StreamAdvance
open Quic.RangesRemove (count)
open Quic.RangesAdd (Interval readWord plan wellFormed)

variable {p : Buffers} {s : Nat} {m u t : Bytes} {h : Heap m p.extent} {ps rs : List Nat}
variable {q : Request} {r : Interval}

theorem retry_bound {prep : Bytes} {omitted : Option Interval} (ok : Permitted m q)
    (a : Queue h q.stream ps) (eq : prepare (mark m q) q.stream q.incoming = (prep,omitted))
    (run : StreamAdvance.Result p.extent q.stream prep ps rs t) :
    count t (q.stream+128) ≤ 4 := by
  have staged := staging ok eq
  have band := band_advance (staged.writes.queue a) staged.cap run
  have keep : ∀ i, q.stream+128 ≤ i → i < q.stream+200 → t i = m i := by
    intro i lo hi
    rw [band i (by omega) (by omega)]
    exact (drain_lower rfl staged.cap i hi (by omega)).trans
      (staged.writes i (by omega) (by omega) (by omega))
  rw [(losses_same ok.2.2.2.2 keep).1]
  exact ok.2.2.2.2

set_option maxHeartbeats 1200000 in
theorem View.result (v : View p u m) (fit : q.stream+352 ≤ p.extent)
    (ok : Permitted m q) (a : Queue h q.stream ps)
    (run : StreamAcked.Result p.extent q u ps rs t) :
    ∃ final, StreamAcked.Result p.extent q m ps rs final ∧ View p t final := by
  unfold StreamAcked.Result at run
  rw [v.resetView fit] at run
  cases held : reset m q.stream with
  | true =>
    rw [held,if_pos rfl] at run
    exact ⟨m,by simp [StreamAcked.Result,held,run.1],run.2.symm ▸ v⟩
  | false =>
    obtain ⟨prep,omitted,eq⟩ : ∃ prep omitted, prepare (mark m q) q.stream q.incoming = (prep,omitted) :=
      ⟨_,_,rfl⟩
    have same := v.stageView fit ok
    dsimp only at same
    rw [eq] at same
    have st := staging ok eq
    rw [held,if_neg (by decide)] at run
    obtain ⟨advanced,move,out,_⟩ := run
    obtain ⟨last,path,view⟩ := same.1.symm.advance fit (chunks_fit a) st.cap move
    refine ⟨_,finish_result ok held a eq path,?_⟩
    have eqOut : t = StreamAcked.retry advanced q.stream (prepare (mark u q) q.stream q.incoming).2 := out
    rw [eqOut,same.2]
    have small := retry_bound ok a eq path
    cases omitted with
    | none => exact view
    | some r => exact view.retry fit small r

end Quic.StreamAcked.Registered

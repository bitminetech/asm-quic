import Proofs.QuicFrameStreamReceiver

namespace Quic.FrameStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamDropRx (readLE_agree readLE_succ)

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {b c : Buffers} {m n x y : Bytes} {r : Resources b m} {q : Resources c n}
  {o : Owned r} {j : Owned q} {h : Header} {p : Profile}


theorem SameInput.requestEq (eq : SameInput b c m n) (r : Resources b m) (q : Resources c n) :
    r.q = q.q := by
  have word (i : Nat) (fit : i+8 ≤ 32) : readLE m (b.request.toNat+i) 8 =
      readLE n (c.request.toNat+i) 8 := by
    apply readLE_agree
    intro k hk
    simpa only [view,Nat.add_assoc] using eq.request (i+k) (by omega)
  have a := word 0 (by decide)
  rw [Nat.add_zero,Nat.add_zero,r.conn,q.conn] at a
  have d := r.first.symm.trans ((word 8 (by decide)).trans q.first)
  have e := r.stop.symm.trans ((word 16 (by decide)).trans q.stop)
  have f := r.kind.symm.trans ((word 24 (by decide)).trans q.kind)
  cases z : r.q; cases w : q.q; rw [z,w] at a d e f; congr

theorem SameInput.parsed (eq : SameInput b c m n) (r : Resources b m) (q : Resources c n) :
    decoded r = decoded q := by
  unfold decoded
  rw [← eq.requestEq r q]
  congr 1
  unfold wire
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have endOK := r.extent
  exact eq.packet (r.q.first+i) (by omega)

def Ready (o : Owned r) := ∀ h, decoded r = some h → ∃ x, Staged o h x

theorem sameResult (g : Geometry p b) (f : Geometry p c)
    (eq : SameInput b c m n) (left : Ready o) (right : Ready j) :
    (expected o).status = (expected j).status ∧
    (expected o).error = (expected j).error ∧ (expected o).next = (expected j).next ∧
    Agree b.extent (expected o).arena (expected j).arena := by
  have same := eq.parsed r q
  cases d : decoded r with
  | none =>
    have other := same.symm.trans d
    unfold decoded at d other
    rw [expected,expected,reference,reference,d,other]
    exact ⟨rfl,rfl,rfl,eq.state⟩
  | some u =>
    have other := same.symm.trans d
    obtain ⟨x,s⟩ := left u d
    obtain ⟨y,t⟩ := right u other
    have agree : OnStreamFrame.Registered.SameInput (b.receiver u) (c.receiver u) x y := by
      refine ⟨eq.extent,?_,rfl,?_,matchingRequest s t (congrArg Request.conn (eq.requestEq r q))⟩
      · intro i hi
        exact (s.arena i hi).symm.trans ((eq.state i hi).trans (t.arena i (eq.extent ▸ hi)))
      · intro i hi
        change i < u.skip+u.count at hi
        have inRange := (headerBounds g d).2.2.2.2.2.2
        have endOK := r.extent
        exact (s.source i hi).symm.trans
          ((eq.packet (u.base+i) (by omega)).trans (t.source i hi))
    obtain ⟨_,err,arena⟩ := OnStreamFrame.Registered.sameResult s.resources t.resources s.owned t.owned agree
    obtain ⟨es,as⟩ := receiverResult s g
    obtain ⟨et,at'⟩ := receiverResult t f
    have head : (expected o).status = (expected j).status ∧
        (expected o).next = (expected j).next := by
      unfold decoded at d other
      rw [expected,expected,reference,reference,d,other]
      exact ⟨rfl,rfl⟩
    refine ⟨head.1,es.symm.trans (err.trans et),head.2,?_⟩
    intro i hi
    exact (as i hi).symm.trans ((arena i hi).trans (at' i (eq.extent ▸ hi)))

theorem rollback {actual : Bytes} (report : Outcome o actual)
    (bad : BitVec.ofNat 64 (expected o).status ≠ 0) : Agree b.extent actual (view m b.state) := by
  unfold Outcome expected reference at report
  unfold expected reference at bad
  split at report
  · exact report
  · rename_i d
    rw [d] at bad
    exact (bad rfl).elim

end Quic.FrameStream.Registered

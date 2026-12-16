import Proofs.QuicStreamAckedLossValid
import Proofs.QuicStreamAckedLossView

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamLost.Linked (sites childPC text entry)
open Quic.StreamLoss.Registered (frameSize stackLimit Holds)
open Quic.RangesAdd (Interval)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {s : Nat} {m orig : Bytes} {r : Interval}

set_option maxHeartbeats 1200000

theorem Recovery.load (recov : Recovery d p s) (bound : Bound d p)
    (im : ∀ i (hi : i < (image pr).length), m (p.entry.toNat+i) = (image pr)[i])
    (body : Holds m ((lossLayout p pr s).code pr) (text pr)) :
    StreamLoss.Registered.Loaded (lossLayout p pr s) (lossSite pr) (d.load .retry) recov.nested m := by
  obtain ⟨entryEq,site,member,_⟩ := lossFacts pr
  refine ⟨bound.dest .retry,(bound.ret .retry).symm,(d.destination .retry).trans entryEq,
    member,(d.call .retry).trans site,recov.shared.trans (d.shared .retry).symm,recov.target,
    recov.caller,?_,(bound.loss_window s im).2.2,body⟩
  change _ = p.entry + BitVec.ofNat 64 (Site.insert.target pr)
  rw [← bound.dest .insert,recov.nested.entryIdentity,(d.load .insert).entryIdentity,recov.shared,
    d.shared,recov.target,d.destination]
  exact congrArg (· + l.slide) (addRegistered pr false).1.symm

structure LossData (a : Input orig p) (recov : Recovery d p (request orig p).stream)
    (m : Bytes) (r : Interval) (c : StreamLoss.Registered.Data pr) : Prop where
  layout : c.b = lossLayout p pr (request orig p).stream
  load : c.load = d.load .retry
  nested : c.childLoad = recov.nested
  site : c.e = lossSite pr
  data : c.m = m
  key : c.key = (publicKey a).loss pr r
  output : stateBytes c.output p = retry (stateBytes m p) (request orig p).stream (some r)

theorem Recovery.admitted (a : Input orig p) (recov : Recovery d p (request orig p).stream)
    (g : Geometry pr p) (align : p.sp.toNat % 16 = pr.stack) (bound : Bound d p)
    (im : ∀ i (hi : i < (image pr).length), m (p.entry.toNat+i) = (image pr)[i])
    (body : Holds m ((lossLayout p pr (request orig p).stream).code pr) (text pr))
    (params : StreamLost.requestAt m (p.arg pr).toNat = retransmit r)
    (out : Advanced a (stateBytes m p)) (omitted : (phase orig p).2 = some r) :
    ∃ c, LossData a recov m r c := by
  let s := (request orig p).stream
  let b := lossLayout p pr s
  let v := StreamLost.stateAt (stateBytes m p) s
  obtain ⟨rs,final,_,res,view,_⟩ := out
  have info := a.loss_info res view
  have atState : b.state.toNat = p.state.toNat+s := g.loss_state a.slot_fit
  have state : StreamLost.stateAt m b.state.toNat = v := by rw [atState,absolute_state]
  have active : RangesAdd.active m (b.state.toNat+128) =
      RangesAdd.active (stateBytes m p) (s+128) := by rw [atState,Nat.add_assoc,absolute_active]
  have small : RangesRemove.count m (b.state.toNat+128) ≤ 4 := by
    rw [atState,Nat.add_assoc]
    exact info.small
  have order : RangesAdd.wellFormed (RangesAdd.active m (b.state.toNat+128)) := by
    rw [active]
    exact info.ordered
  have valid := recov.admit g align a.slot_fit a.queue.slot.aligned bound im
  have loaded := recov.load bound im body
  have ok := (a.stage.retryRange r (by rw [omitted];rfl)).2
  let c : StreamLoss.Registered.Data pr := ⟨b,lossSite pr,lossLoan p pr s,d.load .retry,recov.nested,
    valid,m,v,retransmit r,loaded,state,params,ok,.inl rfl,small,order⟩
  refine ⟨c,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · change StreamLoss.Registered.Public.mk b v.reset (v.acks.getLsbD 63) v.acknowledged
      (retransmit r) (RangesAdd.active m (b.state.toNat+128)) = _
    rw [active]
    exact congrArg (fun e => StreamLoss.Registered.Public.mk b v.reset (v.acks.getLsbD 63)
      v.acknowledged (retransmit r) e) info.entries |>.trans (by
        change StreamLoss.Registered.Public.mk b (reset (stateBytes m p) s)
          (StreamAdvance.finSeen s (stateBytes m p)) (StreamAdvance.frontier s (stateBytes m p))
          (retransmit r) (publicKey a).losses = _
        unfold s
        rw [info.resetEq,info.fin,info.front]
        rfl)
  · change stateBytes (StreamLost.update m b.state.toNat v (retransmit r)) p = _
    rw [← state,atState]
    exact absolute_retry m p s r

end Quic.StreamAcked.Registered

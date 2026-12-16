import Proofs.QuicRefLostIsolation
import Proofs.QuicStreamAckedLossView

namespace Quic.RefLost.Registered

open Quic.HeapAlloc (Bytes)
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.RangesRemove (count)
open Quic.RangesAdd (active wellFormed plan)
open Quic.StreamLost (stateAt requestAt)
open Quic.StreamAcked.Registered (absolute_active absolute_state absolute_splice losses_same)

set_option maxHeartbeats 3400000
set_option maxRecDepth 28000

variable {p : Buffers} {pr : Profile} {orig m : Bytes} {q : StreamLost.Request}
variable {a : Input orig p} {off : Address}

theorem Geometry.arg_valid (g : Geometry pr p) : (Region.mk (p.arg pr) 32).Valid :=
  Nat.le_trans (g.stack_read g.arg_area).2 g.stackValid

def node (p : Buffers) : StreamAcked.Registered.Buffers :=
  ⟨p.entry,p.state,p.request,p.sp,p.ret,p.extent⟩

structure Transfer (pr : Profile) (a : Input orig p) (q : StreamLost.Request) (m : Bytes)
    (off : Address) : Prop where
  live : off ≠ 0
  offset : off = RefAcked.lookup (stateBytes orig p) (refOffset orig p).toNat
  view : View p (stateBytes m p) (stateBytes orig p)
  params : StreamLost.requestAt m (p.arg pr).toNat = q
  range : q = lossRequest (stateBytes orig p) (refOffset orig p).toNat
  route : action (stateBytes orig p) (request orig p) = .stream off.toNat q

namespace Transfer
variable (x : Transfer pr a q m off)
include x

theorem fit : off.toNat+352 ≤ p.extent := by
  have yes := x.live
  rw [x.offset] at yes ⊢
  exact (a.live yes).1

theorem aligned : off.toNat % 8 = 0 := by
  have yes := x.live
  rw [x.offset] at yes ⊢
  exact (a.live yes).2.2

theorem sameState :
    stateAt m (p.state.toNat+off.toNat) = stateAt (stateBytes orig p) off.toNat := by
  refine (absolute_state m (node p) off.toNat).trans ?_
  change stateAt (stateBytes m p) _ = _
  have fit := x.fit
  unfold stateAt
  rw [x.view.word (i := off.toNat+48) (by omega),
    x.view.word (i := off.toNat+112) (by omega),x.view.word (i := off.toNat+200) (by omega)]

theorem losses :
    count (stateBytes m p) (off.toNat+128) = count (stateBytes orig p) (off.toNat+128) ∧
    active (stateBytes m p) (off.toNat+128) = active (stateBytes orig p) (off.toNat+128) :=
  losses_same (s := off.toNat) (m := stateBytes orig p) (u := stateBytes m p) (a.valid off.toNat q x.route).1 fun i _ hi => x.view i (by have := x.fit; omega)

theorem absolute :
    active m (p.state.toNat+off.toNat+128) = active (stateBytes orig p) (off.toNat+128) := by
  rw [Nat.add_assoc]
  exact (absolute_active m (node p) _).trans x.losses.2

theorem eligible :
    count m (p.state.toNat+off.toNat+128) ≤ 4 ∧
    wellFormed (active m (p.state.toNat+off.toNat+128)) := by
  rw [x.absolute,Nat.add_assoc]
  change count (stateBytes m p) (off.toNat+128) ≤ 4 ∧ _
  rw [x.losses.1]
  exact a.valid off.toNat q x.route

theorem effect :
    let r := off.toNat
    let v := stateAt (stateBytes orig p) r
    View p (stateBytes (StreamLost.update m (p.state.toNat+r) v q) p)
      (update (stateBytes orig p) (request orig p)) := by
  intro r v
  have mark : View p (stateBytes (StreamLost.mark m (p.state.toNat+r) v q) p)
      (StreamLost.mark (stateBytes orig p) r v q) := by
    unfold StreamLost.mark
    split
    · intro i hi
      have eq : m (p.state.toNat+i) = stateBytes orig p i := x.view i hi
      simp only [StreamLost.writeWord,stateBytes,Nat.add_assoc,Nat.add_le_add_iff_left,
        Nat.add_lt_add_iff_left,Nat.add_sub_add_left,eq]
      all_goals split <;> first | rfl | exact eq
    · exact x.view
  have cnt : count m (p.state.toNat+r+128) = count (stateBytes orig p) (r+128) := by
    rw [Nat.add_assoc]
    exact x.losses.1
  have entries : active m (p.state.toNat+r+128) = active (stateBytes orig p) (r+128) := x.absolute
  rw [update,x.route]
  change View p _ (StreamLost.update (stateBytes orig p) r v q)
  unfold StreamLost.update
  rw [cnt,entries]
  split
  · cases (plan (active (stateBytes orig p) (r+128)) (StreamLost.lostRange v q)).2 with
    | none => exact mark
    | some op =>
      have shift : ∀ (u : Bytes) c,
          stateBytes (op.byteAfter u (p.state.toNat+r+128) c) p =
          op.byteAfter (stateBytes u p) (r+128) c := by
        intro u c
        rw [Nat.add_assoc]
        exact absolute_splice u (node p) op _ c
      dsimp only
      rw [shift]
      have ok : StreamAcked.Registered.View (node p)
          (stateBytes (StreamLost.mark m (p.state.toNat+r) v q) p)
          (StreamLost.mark (stateBytes orig p) r v q) := mark
      exact ok.lossSplice (s := r) (by change off.toNat+200 ≤ p.extent;have := x.fit;omega)
        op (a.valid off.toNat q x.route).1
  · exact mark

end Transfer
end Quic.RefLost.Registered

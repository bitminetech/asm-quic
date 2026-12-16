import Proofs.QuicStreamAckedRetried
import Proofs.QuicStreamAckedBelow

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

variable {c : StreamLoss.Registered.Data pr} {a : Input orig p}
variable {recov : Recovery d p (request orig p).stream} {u : Bytes}

theorem Geometry.borrow_loss (g : Geometry pr p)
    (hit : ((lossLayout p pr s).frame pr).Contains v) : borrowed pr p v := by
  refine .inr ⟨g.loss_frame_in hit,?_⟩
  rw [← (g.loss_base s).2]
  exact Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (Nat.sub_le _ _) _)

theorem Geometry.outside_loss (g : Geometry pr p) (eq : c.b = lossLayout p pr s)
    (away : ¬ borrowed pr p v) : c.outside v.toNat := by
  unfold StreamLoss.Registered.Data.outside
  rw [eq]
  apply Classical.byContradiction
  intro bad
  apply away
  apply g.borrow_loss (s := s)
  have lim : pr.stack ≤ stackLimit pr := by cases pr <;> decide
  have half := (g.loss_base s).2
  have sp := g.child_nat
  change ¬ (v.toNat < ((lossLayout p pr s).stack pr).base.toNat ∨
    (p.childSP pr).toNat ≤ v.toNat) at bad
  change ((lossLayout p pr s).stack pr).base.toNat ≤ v.toNat ∧
    v.toNat < ((lossLayout p pr s).stack pr).base.toNat + frameSize pr
  unfold frameSize
  omega

theorem LossData.view (info : LossData a recov m r c) (g : Geometry pr p)
    (same : ∀ i, c.outside i → u i = c.output i) :
    View p (stateBytes u p) (retry (stateBytes m p) (request orig p).stream (some r)) := by
  rw [← info.output]
  intro i hi
  apply same
  let v := p.state + BitVec.ofNat 64 i
  have eq : v.toNat = p.state.toNat + i := offset_nat g.stateValid hi (by decide : 0 < 1)
  have state : p.ram.Contains v := by
    change p.state.toNat ≤ v.toNat ∧ v.toNat < p.state.toNat + p.extent
    omega
  rw [← eq]
  unfold StreamLoss.Registered.Data.outside
  rw [info.layout]
  apply Classical.byContradiction
  intro bad
  apply g.stateApart v state
  apply stack_in
  apply g.loss_stack_in (s := (request orig p).stream)
  have base := (g.loss_base (request orig p).stream).2
  have sp := g.child_nat
  change ¬ (v.toNat < ((lossLayout p pr (request orig p).stream).stack pr).base.toNat ∨
    (p.childSP pr).toNat ≤ v.toNat) at bad
  change ((lossLayout p pr (request orig p).stream).stack pr).base.toNat ≤ v.toNat ∧
    v.toNat < ((lossLayout p pr (request orig p).stream).stack pr).base.toNat + stackLimit pr
  omega

theorem LossData.outside (info : LossData a recov m r c) (g : Geometry pr p)
    (away : ¬ borrowed pr p v) : c.output v.toNat = m v.toNat := by
  have state : ¬ c.b.ram.Contains v := by
    rw [info.layout]
    exact fun hit => away (.inl (g.loss_ram a.slot_fit hit))
  have req : c.q = retransmit r := congrArg StreamLoss.Registered.Public.q info.key
  have raw : c.output = retry m c.b.state.toNat (some r) := by
    unfold StreamLoss.Registered.Data.output
    rw [req,← c.state,info.data]
    rfl
  rw [raw]
  apply retry_outside
  change ¬ (c.b.state.toNat ≤ v.toNat ∧ v.toNat < c.b.state.toNat + 352) at state
  omega

end Quic.StreamAcked.Registered

import Proofs.QuicStreamAckedLossSpace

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

variable {n : Nat}

theorem Geometry.loss_inside (g : Geometry pr p) (fit : s+352 ≤ p.extent)
    (h : inside (lossLayout p pr s).ram v n) : inside p.ram v n := by
  change (lossLayout p pr s).state.toNat ≤ v.toNat ∧
    v.toNat + n ≤ (lossLayout p pr s).state.toNat + 352 at h
  rw [g.loss_state fit] at h
  change p.state.toNat ≤ v.toNat ∧ v.toNat + n ≤ p.state.toNat + p.extent
  omega

theorem Geometry.loss_arg (g : Geometry pr p) (h : inside (lossLayout p pr s).input v n) :
    inside (p.stackRead pr) v n :=
  g.stack_read ⟨Nat.le_trans g.arg_area.1 h.1,Nat.le_trans h.2
    (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) _) g.arg_area.2)⟩

theorem Geometry.loss_below (g : Geometry pr p)
    (h : inside ((lossLayout p pr s).stack pr) v n) : inside (p.stackWrite pr) v n :=
  ⟨Nat.le_trans (g.loss_stack s).1 h.1,Nat.le_trans h.2 (g.loss_stack s).2⟩

end Quic.StreamAcked.Registered

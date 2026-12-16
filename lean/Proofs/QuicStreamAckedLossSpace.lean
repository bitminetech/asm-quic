import Proofs.QuicStreamAckedMoveMaps
import Expected.QuicStreamAckedRecovery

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

namespace Geometry
variable (g : Geometry pr p)
include g

theorem loss_state (fit : s+352 ≤ p.extent) :
    (lossLayout p pr s).state.toNat = p.state.toNat + s :=
  offset_nat g.stateValid fit (by decide : 0 < 352)

theorem loss_space (s : Nat) :
    frameSize pr ≤ (lossLayout p pr s).sp.toNat := by
  have a := g.space
  have b := g.child_nat
  have c := g.frame_nat
  change frameSize pr ≤ (p.childSP pr).toNat
  unfold frameSize
  unfold totalSize at a
  omega

theorem loss_base (s : Nat) :
    ((lossLayout p pr s).stack pr).base.toNat = (p.stackWrite pr).base.toNat ∧
    ((lossLayout p pr s).stack pr).base.toNat + stackLimit pr = (p.frameBase pr).toNat := by
  have a := g.space
  have b := g.child_nat
  have c := g.frame_nat
  have step : pr.stack ≤ stackLimit pr := by cases pr <;> decide
  have space : frameSize pr ≤ (p.childSP pr).toNat := g.loss_space s
  have bound := (p.childSP pr).isLt
  have e : ((lossLayout p pr s).stack pr).base.toNat = (p.childSP pr).toNat - frameSize pr := by
    change (p.childSP pr - BitVec.ofNat 64 (frameSize pr)).toNat = _
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  rw [e,g.stack_nat]
  unfold totalSize at *
  unfold frameSize
  omega

theorem loss_stack (s : Nat) :
    inside (p.stackWrite pr) ((lossLayout p pr s).stack pr).base (stackLimit pr) :=
  ⟨by rw [(g.loss_base s).1];exact Nat.le_refl _,by rw [(g.loss_base s).1];exact Nat.add_le_add_left (Nat.le_add_left _ _) _⟩

theorem loss_stack_in (h : ((lossLayout p pr s).stack pr).Contains v) :
    (p.stackWrite pr).Contains v :=
  ⟨Nat.le_trans (g.loss_stack s).1 h.1,Nat.lt_of_lt_of_le h.2 (g.loss_stack s).2⟩

theorem loss_frame_in (h : ((lossLayout p pr s).frame pr).Contains v) :
    (p.stackWrite pr).Contains v :=
  g.loss_stack_in (s := s) ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (Nat.sub_le _ _) _)⟩

theorem loss_local (h : (lossLayout p pr s).input.Contains v) :
    (p.stackWrite pr).Contains v :=
  ⟨Nat.le_trans g.arg_area.1 h.1,Nat.lt_of_lt_of_le h.2 (Nat.le_trans (Nat.add_le_add_left (by decide : 24 ≤ 32) _) g.arg_area.2)⟩

theorem loss_separate (s : Nat) :
    (lossLayout p pr s).input.Disjoint ((lossLayout p pr s).stack pr) := by
  intro a loc hit
  have bound : (p.arg pr).toNat ≤ a.toNat := loc.1
  have hi : a.toNat < (p.frameBase pr).toNat := by rw [← (g.loss_base s).2];exact hit.2
  rw [g.arg_nat] at bound
  omega

theorem loss_ram (fit : s+352 ≤ p.extent) (h : (lossLayout p pr s).ram.Contains v) :
    p.ram.Contains v := by
  change (lossLayout p pr s).state.toNat ≤ v.toNat ∧
    v.toNat < (lossLayout p pr s).state.toNat + 352 at h
  rw [g.loss_state fit] at h
  change p.state.toNat ≤ v.toNat ∧ v.toNat < p.state.toNat + p.extent
  omega

theorem loss_valid (fit : s+352 ≤ p.extent) : (lossLayout p pr s).ram.Valid := by
  change (lossLayout p pr s).state.toNat + 352 ≤ 2^64
  rw [g.loss_state fit,Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left fit _) g.stateValid

end Geometry
end Quic.StreamAcked.Registered

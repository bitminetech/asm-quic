import Proofs.QuicPeerStreamAgree
import Proofs.QuicPeerStreamSaving

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {v x : Address}

theorem state_preserves (g : Geometry p b) (ok : inside b.arena v 8)
    (stack : inside (b.stack p) x 8) (mem : Bytes) (w : Address) :
    wordAt (Quic.StreamFree.Registered.written mem v w) x = wordAt mem x := by
  apply wordPreserved
  have apart := g.stateApart (r := b.stack p) (by simp)
  by_cases lower : v.toNat ≤ x.toNat
  · left
    apply Nat.le_of_not_lt
    intro overlap
    exact apart x (submem ok (x := x) ⟨lower,overlap⟩)
      (submem stack (x := x) ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 8; decide)⟩)
  · right
    apply Nat.le_of_not_lt
    intro overlap
    exact apart v (submem ok (x := v) ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by change 0 < 8; decide)⟩)
      (submem stack (x := v) ⟨by change x.toNat ≤ v.toNat; omega,overlap⟩)

variable {orig y : Bytes} {k : Nat}

theorem countRoom (a : Resources b orig) : a.layout.base.conn + 2160 + 8 ≤ b.extent := by
  have low := a.input.bounds.root_fit
  have high := a.input.bounds.extent
  unfold StreamFree.Layout.root at low
  omega

theorem countCell (g : Geometry p b) (a : Resources b orig) :
    inside b.arena (connPtr a + 2160) 8 ∧ (connPtr a + 2160).toNat % 8 = 0 := by
  have h := View.paramField (mem := orig) (fun _ _ => rfl) g a (d := 2160) (by decide) (by decide)
  exact ⟨h.insideState,h.aligned⟩

theorem countUpdate (g : Geometry p b) (a : Resources b orig) (bound : k < 2^60)
    (same : Agree b.extent (view mem b.state) y) :
    Agree b.extent
      (view (Quic.StreamFree.Registered.written mem (connPtr a + 2160) (BitVec.ofNat 64 (k+1))) b.state)
      ((countWrite a.layout (k+1)).apply y) := by
  have pos : (connPtr a + 2160).toNat = b.state.toNat + (a.layout.base.conn + 2160) := by
    have eq : connPtr a + 2160 = b.state + BitVec.ofNat 64 (a.layout.base.conn + 2160) := by
      rw [connPtr,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    rw [eq]
    exact offset_nat g.state (countRoom a) (by decide)
  have small : k + 1 < 2^64 := by omega
  intro j hj
  have read : mem (b.state.toNat+j) = y j := same j hj
  simp only [view,Quic.StreamFree.Registered.written,Write.apply,countWrite,pos,read,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,Nat.add_sub_add_left,Nat.add_le_add_iff_left,
    Nat.add_assoc,Nat.add_lt_add_iff_left]

end Quic.PeerStream.Registered

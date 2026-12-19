import Proofs.QuicOnLossTimerBinding
import Proofs.QuicOnLossTimerSaving
import Proofs.QuicOnLossTimerUnackedLink
import Proofs.QuicOnLossTimerSentAgreement
import Proofs.QuicStreamFreeSaved

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000



open CryptoUnacked (callerBytes linkedSite stackRegion Public publicKey)


open Quic.StreamFree.Registered (subvalid subinside)

theorem Geometry.uStackFits (g : Geometry pr p) (l : Load pr) (r : SentRing)
    (q : SetLossTimer.Space) :
    let st := stackRegion pr (ukey pr p l r q)
    inside (p.stack pr) st.base st.size :=
  subinside (Geometry.scratchStack pr p) (g.unackedStack l r q).1

theorem Bound.unacked_geometry (h : Bound l d p) (g : Geometry pr p)
    {read : Address → BitVec 8} (im : readsImage read p.entry (fetchImage pr))
    (r : SentRing) (q : SetLossTimer.Space) (sz : Nat)
    (ok : (Region.mk (p.child .unacked) sz).Valid)
    (st : (p.stack pr).Disjoint ⟨p.child .unacked,sz⟩)
    (sep : (p.code pr).Disjoint ⟨p.child .unacked,sz⟩) :
    CryptoUnacked.Geometry pr sz (callerBytes pr).length (ukey pr p (d 8) r q) := by
  obtain ⟨_,caller,away⟩ := h.unacked_link g im
  let area := stackRegion pr (ukey pr p (d 8) r q)
  have size : inside (p.stack pr) area.base area.size := g.uStackFits (d 8) r q
  have front : area.base.toNat + area.size ≤ (p.fp pr).toNat := (g.unackedStack (d 8) r q).2
  have state := g.stateApart (r := p.stack pr) (by simp)
  have out := g.pnInput.read
  rw [← h.unacked] at ok st sep
  refine ⟨ok,caller,subvalid g.stack size,?_,?_,?_⟩
  · intro reg member x hx other
    have hit := submem out (x := x) hx
    rcases List.mem_cons.mp member with rfl|member
    · exact state x other hit
    rcases List.mem_cons.mp member with rfl|member
    · change (p.pnInput pr).toNat ≤ x.toNat ∧ _ at hx
      have top : x.toNat < (p.work pr).toNat + 16 := other.2
      rw [g.work_nat] at top
      rw [g.pn_input_nat] at hx
      omega
    rcases List.mem_cons.mp member with rfl|member
    · exact st x hit other
    rcases List.mem_cons.mp member with rfl|member
    · exact away x hit other
    have eq := List.mem_singleton.mp member
    subst reg
    have top : x.toNat < area.base.toNat + area.size := other.2
    have bottom : (p.pnInput pr).toNat ≤ x.toNat := hx.1
    rw [g.pn_input_nat] at bottom
    omega
  · intro reg member x hx other
    have hit := submem size (x := x) hx
    rcases List.mem_cons.mp member with rfl|member
    · exact state x other hit
    rcases List.mem_cons.mp member with rfl|member
    · have top : x.toNat < area.base.toNat + area.size := hx.2
      have bottom : (p.work pr).toNat ≤ x.toNat := other.1
      rw [g.work_nat] at bottom
      omega
    rcases List.mem_cons.mp member with rfl|member
    · exact st x hit other
    have eq := List.mem_singleton.mp member
    subst reg
    exact away x hit other
  · change ¬ (Region.mk (d 8).actualEntry sz).Contains (CryptoUnacked.returnPC (d 8))
    rw [h.afterCall]
    exact sep _ (g.resumeInside _)

theorem uBorrowed (pr : Profile) (k : Public) (sz : Nat) :
    CryptoUnacked.Borrowed pr sz (callerBytes pr).length k [] :=
  ⟨by simp,by simp,by simp⟩

end Quic.OnLossTimer.Registered

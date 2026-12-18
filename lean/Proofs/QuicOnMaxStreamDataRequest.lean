import Proofs.QuicOnMaxStreamDataSaving
import Proofs.QuicOnMaxStreamDataInner
import Proofs.QuicOnMaxStreamDataInvariant

namespace Quic.OnMaxStreamData.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem subvalid wordAt)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamDropRx (readLE_agree)

variable {prof : Profile} {p : Buffers} {v : Address} {mem m : Bytes}

theorem Geometry.requestWords (g : Geometry prof p) :
    inside p.input p.request 8 ∧ inside p.input (p.request+8) 8 ∧
    (p.request+8).toNat = p.request.toNat + 8 := by
  have eq : (p.request+8).toNat = p.request.toNat + 8 :=
    offset_nat (d := 8) (w := 8) g.event (by change 8+8 ≤ 24; decide) (by decide)
  refine ⟨⟨Nat.le_refl _,?_⟩,⟨?_,?_⟩,eq⟩ <;> simp only [inside,Buffers.input,eq] <;> omega

theorem View.read (h : View p mem m) (g : Geometry prof p)
    (ok : inside p.input v 8 ∨ inside p.arena v 8) :
    readLE mem v.toNat 8 = readLE m v.toNat 8 := by
  have fit : v.toNat + 8 ≤ 2^64 := ok.elim (subvalid g.event) (subvalid g.state)
  apply readLE_agree
  intro i hi
  let x := BitVec.ofNat 64 (v.toNat+i)
  have eq : x.toNat = v.toNat+i := by
    simp only [x,BitVec.toNat_ofNat]; omega
  have hit : (Region.mk v 8).Contains x := by
    simp only [Region.Contains,eq]; omega
  rw [← eq]
  exact h x (ok.imp (fun a => submem a hit) (fun a => submem a hit))

theorem Geometry.maximum (g : Geometry prof p) :
    inside p.input (p.request + 16) 8 ∧
    (p.request+16).toNat = p.request.toNat + 16 ∧ (p.request+16).toNat % 8 = 0 := by
  have eq : (p.request + 16).toNat = p.request.toNat + 16 :=
    offset_nat (d := 16) (w := 8) g.event (by change 16+8 ≤ 24; decide) (by decide)
  have := g.requestAlign
  refine ⟨?_,eq,?_⟩ <;> simp only [inside,Buffers.input,eq] <;> omega

theorem View.maximum (h : View p mem m) (g : Geometry prof p) (r : Resources p m) :
    wordAt mem (p.request + 16) = BitVec.ofNat 64 r.maximum.val := by
  rw [wordAt,h.read g (.inl g.maximum.1),g.maximum.2.1,r.value]

theorem View.agree (h : View p mem m) (g : Geometry prof p) :
    PeerStream.Registered.Agree p.extent (view mem p.state) (view m p.state) := by
  intro i hi
  have fit : p.state.toNat + p.extent ≤ 2^64 := g.state
  let x := BitVec.ofNat 64 (p.state.toNat + i)
  have eq : x.toNat = p.state.toNat + i := by simp only [x,BitVec.toNat_ofNat]; omega
  have hit : p.arena.Contains x := by simp only [Buffers.arena,Region.Contains,eq]; omega
  unfold view
  rw [← eq]
  exact h x (.inr hit)

theorem View.peerInput (h : View p mem m) (g : Geometry prof p) (r : Resources p m) :
    PeerStream.Input r.peer.layout p.extent (view mem p.state) r.peer.members r.peer.id := by
  have same := h.agree g
  have data := r.peer.input
  have d := same.directory data.directory
  have lo := data.bounds.root_fit
  have hi := data.bounds.extent
  unfold StreamFree.Layout.root at lo
  have field (i : Nat) (ok : i ≤ 2184) :=
    same.read (k := r.peer.layout.base.conn+i) (w := 8) (by unfold Buffers.extent; omega)
  refine ⟨d.bounds,d.header,d.distinct,d.chain,?_,?_,?_,?_⟩
  · rw [field 16 (by decide)]; exact data.role
  · rw [field 2152 (by decide)]; exact data.localCount
  · rw [field 2160 (by decide), field 2168 (by decide)]; exact data.peerCount
  · rw [field 2168 (by decide)]; exact data.limit

def borrow (h : View p mem m) (g : Geometry prof p) (r : Resources p m) :
    PeerStream.Registered.Resources p.peer mem where
  layout := r.peer.layout
  id := r.peer.id
  members := r.peer.members
  owner := (h.read g (.inl g.requestWords.1)).trans r.peer.owner
  query := by
    have v := h.read g (.inl g.requestWords.2.1)
    rw [g.requestWords.2.2] at v
    exact v.trans r.peer.query
  input := h.peerInput g r

theorem borrowOutcome (h : View p mem m) (g : Geometry prof p) (r : Resources p m) :
    PeerStream.Registered.SameOutcome p.extent
      (PeerStream.Registered.expected (borrow h g r)) (PeerStream.Registered.expected r.peer) :=
  (h.agree g).reference (h.peerInput g r).directory _

end Quic.OnMaxStreamData.Registered

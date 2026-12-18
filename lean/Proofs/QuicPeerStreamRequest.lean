import Proofs.QuicPeerStreamSaving
import Expected.QuicPeerStreamEntry

namespace Quic.PeerStream.Registered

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
    offset_nat (d := 8) (w := 8) g.event (by change 8+8 ≤ 16; decide) (by decide)
  refine ⟨⟨Nat.le_refl _,?_⟩,⟨?_,?_⟩,eq⟩ <;> simp only [inside,Buffers.input,eq] <;> omega

theorem View.same (h : View p mem m) (g : Geometry prof p)
    (ok : inside p.input v 8 ∨ inside p.arena v 8) :
    wordAt mem v = wordAt m v := by
  have fit : v.toNat + 8 ≤ 2^64 := ok.elim (subvalid g.event) (subvalid g.state)
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  let x := BitVec.ofNat 64 (v.toNat+i)
  have eq : x.toNat = v.toNat+i := by
    simp only [x,BitVec.toNat_ofNat]; omega
  have hit : (Region.mk v 8).Contains x := by
    simp only [Region.Contains,eq]; omega
  rw [← eq]
  exact h x (ok.imp (fun a => submem a hit) (fun a => submem a hit))

theorem View.owner (h : View p mem m) (g : Geometry prof p) (r : Resources p m) :
    wordAt mem p.request = BitVec.ofNat 64 r.layout.base.conn := by
  rw [h.same g (.inl g.requestWords.1),wordAt,r.owner]

theorem View.query (h : View p mem m) (g : Geometry prof p) (r : Resources p m) :
    wordAt mem (p.request+8) = BitVec.ofNat 64 r.id.val := by
  rw [h.same g (.inl g.requestWords.2.1),wordAt,g.requestWords.2.2,r.query]

end Quic.PeerStream.Registered

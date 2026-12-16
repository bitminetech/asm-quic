import Proofs.QuicStreamAckedMoveEdges

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers} {b : Bool}
variable {v : Address} {n : Nat}

variable {read : Address → BitVec 8}

theorem Bound.covered (h : Bound d p) (g : Geometry pr p) (b : Bool)
    (im : readsImage read p.entry (image pr))
    (op : Address × List UInt8) (ok : partOf pr op = true) :
    let pc := op.1 + (d.load (moveSite b)).slide
    let r : Region := ⟨pc,op.2.length⟩
    let c := moveLayout p pr b
    r.Valid ∧ c.stateRegion.Disjoint r ∧ (c.stackRead pr).Disjoint r ∧
    StreamAdvance.Registered.readsImage read pc op.2 := by
  let off := (op.1 - (linkMap pr).entry).toNat
  unfold partOf at ok
  obtain ⟨pos,fit,exactBytes⟩ := of_decide_eq_true ok
  have pc : op.1 + (d.load (moveSite b)).slide = p.entry + BitVec.ofNat 64 off := by
    rw [d.shared,h.base,l.entryIdentity,h.entry]
    unfold off
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  dsimp only
  rw [pc]
  have loc : (p.entry + BitVec.ofNat 64 off).toNat = p.entry.toNat + off :=
    offset_nat h.valid fit pos
  have valid : p.entry.toNat + (image pr).length ≤ 2^64 := h.valid
  have end_ : off + op.2.length ≤ (image pr).length := fit
  have insideCode (v : Address)
      (hit : (Region.mk (p.entry + BitVec.ofNat 64 off) op.2.length).Contains v) :
      (p.code pr).Contains v := by
    change (p.entry + BitVec.ofNat 64 off).toNat ≤ v.toNat ∧
      v.toNat < (p.entry + BitVec.ofNat 64 off).toNat + op.2.length at hit
    change p.entry.toNat ≤ v.toNat ∧ v.toNat < p.entry.toNat + (image pr).length
    omega
  refine ⟨?_,fun v data hit => g.protect_code (insideCode v hit) (.inl data),
    fun v st hit => g.protect_code (insideCode v hit) (.inr (g.stack_in (b := b) st)),?_⟩
  · change (p.entry + BitVec.ofNat 64 off).toNat + op.2.length ≤ 2^64
    omega
  · intro i hi
    have lt : off + i < (image pr).length := by omega
    have atByte : (image pr)[off+i]? = op.2[i]? := exactBytes ⟨i,hi⟩
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi] at atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add,im _ lt,Option.some.inj atByte]

theorem Bound.move_binding (h : Bound d p) (g : Geometry pr p) (b : Bool)
    (im : readsImage read p.entry (image pr)) :
    StreamAdvance.Registered.callerBinding (d.load (moveSite b)) (moveLayout p pr b) read ∧
    StreamAdvance.Registered.Setup (d.load (moveSite b)) (moveLayout p pr b) read := by
  obtain ⟨entry,site,mem,ok⟩ := moveFacts pr b
  have addr := (d.call _).trans site
  rw [List.all_eq_true] at ok
  refine ⟨⟨(d.destination _).trans entry,movePair pr b,mem,addr,?_⟩,
    movePair pr b,mem,addr,?_⟩
  · let e := (movePair pr b).2
    have path := h.covered g b im (e.site,e.call ++ e.next) (ok _
      (List.mem_append_right _ (List.mem_singleton_self _)))
    rw [(d.load _).callIdentity,addr]
    exact path
  · intro op found
    exact h.covered g b im op (ok _ (List.mem_append_left _ found))

end Quic.StreamAcked.Registered

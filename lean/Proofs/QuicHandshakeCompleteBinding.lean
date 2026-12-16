import Proofs.QuicHandshakeCompleteView
import Proofs.QuicHandshakeCompleteEdges

namespace Quic.HandshakeComplete.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {v : Address} {n : Nat}

def partOf (pr : Profile) (op : Address × List UInt8) : Bool :=
  let off := (op.1 - (linkMap pr).entry).toNat
  decide (0 < op.2.length ∧ off + op.2.length ≤ (fetchImage pr).length ∧
    ∀ i : Fin op.2.length, (fetchImage pr)[off+i.val]? = op.2[i.val]?)

variable {read : Address → BitVec 8}

theorem Bound.covered (h : Bound d p) (g : Geometry pr p) (k : Site)
    (im : readsImage read p.entry (fetchImage pr))
    (op : Address × List UInt8) (ok : partOf pr op = true) :
    let pc := op.1 + (d.load k).slide
    let r : Region := ⟨pc,op.2.length⟩
    r.Valid ∧ p.ram.Disjoint r ∧ (p.stackRead pr).Disjoint r ∧
    readsImage read pc op.2 := by
  let off := (op.1 - (linkMap pr).entry).toNat
  unfold partOf at ok
  obtain ⟨pos,fit,exactBytes⟩ := of_decide_eq_true ok
  have pc : op.1 + (d.load k).slide = p.entry + BitVec.ofNat 64 off := by
    rw [d.shared,h.base,l.entryIdentity,h.entry]
    unfold off
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  dsimp only
  rw [pc]
  have loc : (p.entry + BitVec.ofNat 64 off).toNat = p.entry.toNat + off :=
    offset_nat h.valid fit pos
  have valid : p.entry.toNat + (fetchImage pr).length ≤ 2^64 := h.valid
  have end_ : off + op.2.length ≤ (fetchImage pr).length := fit
  have insideCode (v : Address)
      (hit : (Region.mk (p.entry + BitVec.ofNat 64 off) op.2.length).Contains v) :
      (p.code pr).Contains v := by
    change (p.entry + BitVec.ofNat 64 off).toNat ≤ v.toNat ∧
      v.toNat < (p.entry + BitVec.ofNat 64 off).toNat + op.2.length at hit
    change p.entry.toNat ≤ v.toNat ∧ v.toNat < p.entry.toNat + (fetchImage pr).length
    omega
  refine ⟨?_,fun v data hit => g.protect_code (insideCode v hit) (.inl data),
    fun v st hit => g.codeApart _ (by simp : p.stackRead pr ∈ _) v st (insideCode v hit),?_⟩
  · change (p.entry + BitVec.ofNat 64 off).toNat + op.2.length ≤ 2^64
    omega
  · intro i hi
    have lt : off + i < (fetchImage pr).length := by omega
    have atByte : (fetchImage pr)[off+i]? = op.2[i]? := exactBytes ⟨i,hi⟩
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi] at atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add,im _ lt,Option.some.inj atByte]


end Quic.HandshakeComplete.Registered

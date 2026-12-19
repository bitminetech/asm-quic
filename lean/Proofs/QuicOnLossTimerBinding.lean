import Proofs.QuicOnLossTimerLinks
import Proofs.QuicOnLossTimerFrame
import Expected.QuicSpaceImages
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

structure Bound (l : Load pr) (d : Calls pr) (p : Buffers) : Prop where
  base : p.entry = l.actualEntry
  entry : l.linkedEntry = (linkMap pr).entry
  links : Resolved l d
  located : Located l d p

def partOf (pr : Profile) (op : Address × List UInt8) : Bool :=
  let off := (op.1 - (linkMap pr).entry).toNat
  decide (0 < op.2.length ∧ off + op.2.length ≤ (fetchImage pr).length ∧
    ∀ i : Fin op.2.length, (fetchImage pr)[off+i.val]? = op.2[i.val]?)

variable {read : Address → BitVec 8}

theorem Bound.covered (h : Bound l d p) (g : Geometry pr p) (k : Fin 10)
    (im : readsImage read p.entry (fetchImage pr))
    (op : Address × List UInt8) (ok : partOf pr op = true) :
    let pc := op.1 + (d k).slide
    let r : Region := ⟨pc,op.2.length⟩
    r.Valid ∧ p.arena.Disjoint r ∧ (p.stack pr).Disjoint r ∧
    readsImage read pc op.2 := by
  let off := (op.1 - (linkMap pr).entry).toNat
  unfold partOf at ok
  obtain ⟨pos,fit,exactBytes⟩ := of_decide_eq_true ok
  have pc : op.1 + (d k).slide = p.entry + BitVec.ofNat 64 off := by
    rw [(h.links k).2.2,h.base,l.entryIdentity,h.entry]
    unfold off
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  dsimp only
  rw [pc]
  have loc : (p.entry + BitVec.ofNat 64 off).toNat = p.entry.toNat + off :=
    offset_nat g.code fit pos
  have valid : p.entry.toNat + (fetchImage pr).length ≤ 2^64 := g.code
  have end_ : off + op.2.length ≤ (fetchImage pr).length := fit
  have insideCode (v : Address)
      (hit : (Region.mk (p.entry + BitVec.ofNat 64 off) op.2.length).Contains v) :
      (p.code pr).Contains v := by
    change (p.entry + BitVec.ofNat 64 off).toNat ≤ v.toNat ∧
      v.toNat < (p.entry + BitVec.ofNat 64 off).toNat + op.2.length at hit
    change p.entry.toNat ≤ v.toNat ∧ v.toNat < p.entry.toNat + (fetchImage pr).length
    omega
  refine ⟨?_,fun v data hit => (g.codeProtected (insideCode v hit)).1 data,
    fun v st hit => g.stackApart v st (insideCode v hit),?_⟩
  · change (p.entry + BitVec.ofNat 64 off).toNat + op.2.length ≤ 2^64
    omega
  · intro i hi
    have lt : off + i < (fetchImage pr).length := by omega
    have atByte : (fetchImage pr)[off+i]? = op.2[i]? := exactBytes ⟨i,hi⟩
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi] at atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add,im _ lt,Option.some.inj atByte]


end Quic.OnLossTimer.Registered

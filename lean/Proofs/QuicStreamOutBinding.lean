import Proofs.QuicStreamOutServed
import Expected.QuicVputContract

namespace Quic.StreamOut.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}
set_option maxHeartbeats 8000000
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

open Quic.TPRead.Registered (readsImage)
variable {read : Address → BitVec 8}


def Field.incoming : Field → Nat
  | .resetID => 15
  | .resetCode => 16
  | .resetFinal => 17
  | .stopID => 18
  | .stopCode => 19
  | .creditID => 20
  | .creditValue => 21

def putSite (p : Profile) (k : Field) :=
  (Vput.Registered.incoming p)[k.incoming]?.getD ⟨0,[],[]⟩

def putBlock (p : Profile) (k : Field) : Address × List UInt8 :=
  let q := putSite p k
  ((callSite (k.site p)).edge.site, q.call ++ q.continuation)

def putOffset (p : Profile) (k : Field) :=
  ((callSite (k.site p)).edge.site - (linkMap p).entry).toNat

theorem putFacts (pr : Profile) (k : Field) :
    (callSite (k.site pr)).edge.site = (callSite (k.site pr)).entry + BitVec.ofNat 64 (putSite pr k).offset ∧
    putSite pr k ∈ Vput.Registered.incoming pr ∧
    (putBlock pr k).2.length = Vput.Registered.callExtent pr ∧
    partOf pr (putBlock pr k) = true := by
  have idx : (k.incoming) <
      (Vput.Registered.incoming pr).length := by cases k <;> cases pr <;> decide
  have mem : putSite pr k ∈ Vput.Registered.incoming pr := by
    unfold putSite
    rw [List.getElem?_eq_getElem idx]
    exact List.getElem_mem _
  refine ⟨?_,mem,?_⟩ <;> cases k <;> cases pr <;> decide +kernel

theorem Bound.call (h : Bound l d p) (k : Field) :
    (d (k.site pr)).actualCall = p.entry + BitVec.ofNat 64 (putOffset pr k) := by
  rw [(d (k.site pr)).callIdentity,(h.links (k.site pr)).2.1,(h.links (k.site pr)).2.2,h.base,l.entryIdentity,h.entry,
    putOffset,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  bv_omega

theorem Bound.child (h : Bound l d p) (k : Field) :
    (d (k.site pr)).actualEntry = p.child .varint :=
  (k.target h.located).symm

theorem Bound.linked (h : Bound l d p) (g : Geometry pr p) (k : Field)
    (im : readsImage read p.entry (fetchImage pr)) :
    Vput.Registered.LinkedCall pr (d (k.site pr)) read ∧
    inside (p.code pr) (d (k.site pr)).actualCall (Vput.Registered.callExtent pr) := by
  obtain ⟨site,mem,len,ok⟩ := putFacts pr k
  have address : (d (k.site pr)).linkedCall = (d (k.site pr)).linkedEntry + BitVec.ofNat 64 (putSite pr k).offset := by
    rw [(h.links (k.site pr)).2.1,(h.links (k.site pr)).1,site]
  have delta : (d (k.site pr)).displacement = -BitVec.ofNat 64 (putSite pr k).offset := by
    have eq := (d (k.site pr)).linkedTarget
    rw [address] at eq
    bv_omega
  unfold partOf at ok
  obtain ⟨pos,fit,bytes⟩ := of_decide_eq_true ok
  refine ⟨⟨⟨putSite pr k,mem,address,delta⟩,putSite pr k,mem,address,?_⟩,?_⟩
  · intro i hi
    change i < (putBlock pr k).2.length at hi
    have atByte := bytes ⟨i,hi⟩
    change (fetchImage pr)[putOffset pr k + i]? = (putBlock pr k).2[i]? at atByte
    change putOffset pr k + (putBlock pr k).2.length ≤ _ at fit
    have lt : putOffset pr k + i < (fetchImage pr).length := by omega
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem hi] at atByte
    rw [h.call k,BitVec.add_assoc,← BitVec.ofNat_add,im _ lt,Option.some.inj atByte]
    rfl
  · rw [h.call k,← len]
    exact inside_offset g.code fit pos

variable {b : Buffers} {p : Profile} {l : Load p} {d : Calls p}

theorem Bound.resume (h : Bound l d b) (g : Geometry p b) (k : Field) :
    (b.code p).Contains (continuation (d (k.site p))) ∧
    (continuation (d (k.site p))).toNat = b.entry.toNat + putOffset p k + p.callLength := by
  obtain ⟨_,_,len,ok⟩ := putFacts p k
  unfold partOf at ok
  obtain ⟨_,fit,_⟩ := of_decide_eq_true ok
  change putOffset p k + (putBlock p k).2.length ≤ _ at fit
  rw [len,Vput.Registered.callExtent] at fit
  have pos : 0 < Vput.Registered.continuationLength p := by cases p <;> decide
  have lt : putOffset p k + p.callLength + 1 ≤ (fetchImage p).length := by omega
  rw [continuation,h.call k,BitVec.add_assoc,← BitVec.ofNat_add]
  have eq : (b.entry + BitVec.ofNat 64 (putOffset p k + p.callLength)).toNat =
      b.entry.toNat + (putOffset p k + p.callLength) :=
    offset_nat g.code (w := 1) lt (by decide)
  refine ⟨?_,eq.trans (Nat.add_assoc _ _ _).symm⟩
  simp only [Region.Contains,Buffers.code,eq]
  omega

end Quic.StreamOut.Registered

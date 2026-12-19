import Proofs.QuicAckFrameStack
import Expected.QuicVputContract

namespace Quic.AckFrame.Registered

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


def putSite (p : Profile) (k : Fin 6) :=
  (Vput.Registered.incoming p)[7+k.val]?.getD ⟨0,[],[]⟩

def putBlock (p : Profile) (k : Fin 6) : Address × List UInt8 :=
  let q := putSite p k
  ((callSite p k).edge.site, q.call ++ q.continuation)

def putOffset (p : Profile) (k : Fin 6) :=
  ((callSite p k).edge.site - (linkMap p).entry).toNat

theorem putFacts (pr : Profile) (k : Fin 6) :
    (callSite pr k).edge.site = (callSite pr k).entry + BitVec.ofNat 64 (putSite pr k).offset ∧
    putSite pr k ∈ Vput.Registered.incoming pr ∧
    (putBlock pr k).2.length = Vput.Registered.callExtent pr ∧
    partOf pr (putBlock pr k) = true := by
  have idx : 7 + k.val < (Vput.Registered.incoming pr).length := by
    have size : (Vput.Registered.incoming pr).length ≥ 13 := by cases pr <;> decide
    omega
  have mem : putSite pr k ∈ Vput.Registered.incoming pr := by
    rw [putSite,List.getElem?_eq_getElem idx]
    exact List.getElem_mem _
  refine ⟨?_,mem,?_⟩
  · suffices all : ∀ i : Fin 6, (callSite pr i).edge.site = (callSite pr i).entry +
        BitVec.ofNat 64 (putSite pr i).offset from all k
    cases pr <;> decide +kernel
  · suffices all : ∀ i : Fin 6, (putBlock pr i).2.length = Vput.Registered.callExtent pr ∧
        partOf pr (putBlock pr i) = true from all k
    cases pr <;> decide +kernel

theorem Bound.call (h : Bound l d p) (k : Fin 6) :
    (d k).actualCall = p.entry + BitVec.ofNat 64 (putOffset pr k) := by
  rw [(d k).callIdentity,(h.links k).2.1,(h.links k).2.2,h.base,l.entryIdentity,h.entry,
    putOffset,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  bv_omega

theorem Bound.child (h : Bound l d p) (k : Fin 6) :
    (d k).actualEntry = p.child .put := by
  rw [← h.located.child k]

theorem Bound.linked (h : Bound l d p) (g : Geometry pr p) (k : Fin 6)
    (im : readsImage read p.entry (fetchImage pr)) :
    Vput.Registered.LinkedCall pr (d k) read ∧
    inside (p.code pr) (d k).actualCall (Vput.Registered.callExtent pr) := by
  obtain ⟨site,mem,len,ok⟩ := putFacts pr k
  have address : (d k).linkedCall = (d k).linkedEntry + BitVec.ofNat 64 (putSite pr k).offset := by
    rw [(h.links k).2.1,(h.links k).1,site]
  have delta : (d k).displacement = -BitVec.ofNat 64 (putSite pr k).offset := by
    have eq := (d k).linkedTarget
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

end Quic.AckFrame.Registered

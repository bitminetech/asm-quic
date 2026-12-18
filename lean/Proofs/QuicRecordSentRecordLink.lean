import Proofs.QuicRecordSentRecordGeometry
import Proofs.QuicRecordSentArithmetic

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {m orig : Bytes} {x : Input} {d : Nat}


open Quic.StreamFree.Registered (submem)


open Quic.Put24.Contract (Load)
open Quic.RecordAt.Registered (Position LinkedCall incoming Site callExtent)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

theorem appendPosition (h : Valid x) : Position (lookupInput x) := by
  obtain ⟨_,_,c,i⟩ := h.lookupFields
  exact .reservedAppend x.used i (by rw [c]; exact h.reserved)

theorem apartBytes {u v : Address} {n w i j : Nat}
    (a : (Region.mk u n).Valid) (c : (Region.mk v w).Valid)
    (dis : (Region.mk u n).Disjoint ⟨v,w⟩) (hi : i < n) (hj : j < w) :
    u + BitVec.ofNat 64 i ≠ v + BitVec.ofNat 64 j := by
  intro eq
  have left := offset_in a (a := u) (w := n) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  rw [eq] at left
  exact dis _ left (offset_in c (a := v) (w := w) ⟨Nat.le_refl _,Nat.le_refl _⟩ hj)

def recordOff : Profile → Nat
  | .linuxRV => 52
  | .linuxX86 | .windowsX86 | .macosX86 => 39
  | _ => 48

def firstSite (p : Profile) : Site := (incoming p).head (by cases p <;> simp [incoming])

variable {l : Load p} {c : Calls p}

theorem recordCall (e : Located l c b) (r : Resolved l c) (link : l.linkedEntry = (linkMap p).entry) :
    c.record.actualCall = b.entry + BitVec.ofNat 64 (recordOff p) := by
  have h : (linkMap p).record.site = (linkMap p).entry + BitVec.ofNat 64 (recordOff p) := by
    cases p <;> decide +kernel
  rw [c.record.callIdentity,e.entry,l.entryIdentity,link,r.record.2.1,r.record.2.2,h]
  ac_rfl

theorem recordInside (e : Located l c b) (r : Resolved l c) (link : l.linkedEntry = (linkMap p).entry)
    (g : Geometry p b) : inside (b.code p) c.record.actualCall (callExtent p) := by
  rw [recordCall e r link]
  exact inside_offset g.code (d := recordOff p)
    (by change recordOff p + callExtent p ≤ (fetchImage p).length; cases p <;> decide +kernel)
    (by cases p <;> decide)

theorem imageWindow {text window : List UInt8} {v : Address} {read : Address → BitVec 8}
    (image : readsImage read v text) (eq : window = (text.drop d).take window.length) :
    readsImage read (v + BitVec.ofNat 64 d) window := by
  intro i hi
  have bound : d + i < text.length := by
    have len := congrArg List.length eq
    simp only [List.length_take,List.length_drop] at len
    omega
  rw [BitVec.add_assoc,←BitVec.ofNat_add,image _ bound]
  have h := congrArg (fun t : List UInt8 => t[i]?) eq
  simp only [List.getElem?_take,if_pos hi,List.getElem?_drop,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem bound] at h
  exact congrArg UInt8.toBitVec (Option.some.inj h.symm)

theorem recordLinked (e : Located l c b) (r : Resolved l c) (link : l.linkedEntry = (linkMap p).entry)
    {read} (image : readsImage read b.entry (fetchImage p)) :
    LinkedCall p c.record read := by
  refine ⟨firstSite p,List.head_mem _,?_,?_⟩
  · rw [r.record.1,r.record.2.1]
    cases p <;> decide +kernel
  · rw [recordCall e r link]
    apply imageWindow image
    cases p <;> decide +kernel

end Quic.RecordSent.Registered

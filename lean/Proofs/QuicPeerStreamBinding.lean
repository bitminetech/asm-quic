import Proofs.QuicPeerStreamSaving

namespace Quic.PeerStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFree.Registered (submem subvalid subinside)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {p : Profile} {b : Buffers} {d : Nat} {l : Load p} {c : Calls p}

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

def lookupOff (p : Profile) := if p.stack = 8 then 58 else 68

def createOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 180
  | .linuxRV => 148
  | _ => 165

def findSite (p : Profile) : StreamFind.CallSite :=
  (StreamFind.inbound p)[0]'(by cases p <;> decide +kernel)

theorem lookupCall (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.lookup.actualCall = b.entry + BitVec.ofNat 64 (lookupOff p) := by
  have h : (linkMap p).lookup.site = (linkMap p).entry + BitVec.ofNat 64 (lookupOff p) := by
    cases p <;> decide +kernel
  rw [c.lookup.callIdentity,e.entry,l.entryIdentity,link,r.lookup.2.1,r.lookup.2.2,h]
  ac_rfl

theorem createCall (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.create.actualCall = b.entry + BitVec.ofNat 64 (createOff p) := by
  have h : (linkMap p).create.site = (linkMap p).entry + BitVec.ofNat 64 (createOff p) := by
    cases p <;> decide +kernel
  rw [c.create.callIdentity,e.entry,l.entryIdentity,link,r.create.2.1,r.create.2.2,h]
  ac_rfl

theorem lookupResume (b : Buffers) (p : Profile) :
    b.lookupRet p = b.entry + BitVec.ofNat 64 (lookupOff p) + BitVec.ofNat 64 p.callLength := by
  rw [BitVec.add_assoc]
  cases p <;> rfl

theorem createResume (b : Buffers) (p : Profile) :
    b.createRet p = b.entry + BitVec.ofNat 64 (createOff p) + BitVec.ofNat 64 p.callLength := by
  rw [BitVec.add_assoc]
  cases p <;> rfl

def window (e : Edge) := e.setup ++ e.call ++ e.resume

theorem createEdge (p : Profile) :
    (linkMap p).create ∈ (StreamNew.Registered.linkMap p).incoming := by
  cases p <;> exact List.mem_cons_of_mem _ List.mem_cons_self

theorem lookupBinding {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p))
    (grant : ∀ v n, inside (b.code p) v n →
      ((v = c.lookup.actualCall ∧ n = (findSite p).instruction.length) ∨
       (v = b.lookupRet p ∧ n = (findSite p).resumeLoad.length)) → exec v n) :
    StreamFind.Registered.LoadedCall p c.lookup (b.lookupRet p) read exec := by
  let site := findSite p
  have pos := lookupCall e r link
  have ret := lookupResume b p
  have next : b.lookupRet p = b.entry + BitVec.ofNat 64 (lookupOff p + p.callLength) := by
    rw [ret,BitVec.add_assoc,BitVec.ofNat_add]
  refine ⟨r.lookup.1.trans (by cases p <;> rfl), site, List.getElem_mem _, r.lookup.2.1.trans ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases p <;> rfl
  · rw [pos,ret]
  · rw [pos]
    apply grant
    · exact inside_offset g.code (d := lookupOff p) (by change _ ≤ (fetchImage p).length; unfold site; cases p <;> decide +kernel)
        (by unfold site; cases p <;> decide +kernel)
    · exact .inl ⟨pos.symm,rfl⟩
  · rw [next]
    apply grant
    · exact inside_offset g.code (d := lookupOff p + p.callLength) (by change _ ≤ (fetchImage p).length; unfold site; cases p <;> decide +kernel)
        (by unfold site; cases p <;> decide +kernel)
    · exact .inr ⟨next.symm,rfl⟩
  · intro i
    rw [pos]
    exact imageWindow (window := site.instruction) (d := lookupOff p) image
      (by unfold site; cases p <;> decide +kernel) i.val i.isLt
  · intro i
    rw [next]
    exact imageWindow (window := site.resumeLoad) (d := lookupOff p + p.callLength) image
      (by unfold site; cases p <;> decide +kernel) i.val i.isLt

end Quic.PeerStream.Registered

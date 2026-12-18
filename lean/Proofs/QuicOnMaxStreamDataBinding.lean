import Proofs.QuicOnMaxStreamDataSaving

namespace Quic.OnMaxStreamData.Registered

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

def peerOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 40
  | .linuxRV => 30
  | _ => 14

theorem peerCall (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.peer.actualCall = b.entry + BitVec.ofNat 64 (peerOff p) := by
  have h : (linkMap p).peer.site = (linkMap p).entry + BitVec.ofNat 64 (peerOff p) := by
    cases p <;> decide +kernel
  rw [c.peer.callIdentity,e.entry,l.entryIdentity,link,r.peer.2.1,r.peer.2.2,h]
  ac_rfl

theorem peerResume (b : Buffers) (p : Profile) :
    b.resume p = b.entry + BitVec.ofNat 64 (peerOff p) + BitVec.ofNat 64 p.callLength := by
  rw [BitVec.add_assoc]
  cases p <;> rfl

def window (e : Edge) := e.setup ++ e.call ++ e.resume

theorem peerEdge (p : Profile) :
    (linkMap p).peer ∈ (PeerStream.Registered.linkMap p).incoming := by
  cases p <;> exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ List.mem_cons_self))

theorem peerSize (p : Profile) :
    (window (linkMap p).peer).length ≤ (fetchImage p).length ∧
    peerOff p < (window (linkMap p).peer).length := by
  cases p <;> decide +kernel

theorem peerBytes (p : Profile) :
    window (linkMap p).peer = (fetchImage p).take (window (linkMap p).peer).length := by
  cases p <;> decide +kernel

theorem Geometry.stackEq (g : Geometry p b) :
    b.peer.stackBase p = b.stackBase p := by
  simp only [PeerStream.Registered.Buffers.stackBase,g.peerStack,Buffers.childSP,
    Buffers.fp,Buffers.stackBase,writable,BitVec.ofNat_add,BitVec.sub_sub]

theorem Geometry.innerStack (g : Geometry p b) :
    inside (b.stack p) (b.peer.stackBase p) (PeerStream.Registered.writable p + p.stack) := by
  rw [g.stackEq]
  simp only [inside,Buffers.stack,writable]
  omega

theorem Geometry.innerScratch (g : Geometry p b) :
    inside (b.scratch p) (b.peer.stackBase p) (PeerStream.Registered.writable p) := by
  rw [g.stackEq]
  simp only [inside,Buffers.scratch,writable]
  omega

theorem peerBinding {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p))
    (grant : ∀ v n, inside (b.code p) v n → exec v n) :
    PeerStream.Registered.callerBinding c.peer b.peer read exec := by
  have off : (linkMap p).peer.setup.length = peerOff p := by cases p <;> rfl
  have loc := peerCall e r link
  have base : c.peer.actualCall - BitVec.ofNat 64 (linkMap p).peer.setup.length = b.entry := by
    rw [off,loc,BitVec.add_sub_cancel]
  let text := window (linkMap p).peer
  have fits : inside (b.code p) b.entry text.length :=
    ⟨Nat.le_refl _, Nat.add_le_add_left (peerSize p).1 _⟩
  have pc : c.peer.actualCall.toNat = b.entry.toNat + peerOff p := by
    rw [loc]
    exact offset_nat g.code (w := 1) (Nat.le_trans (peerSize p).2 (peerSize p).1) (by decide)
  have mem : b.code p ∈ b.images p := List.mem_cons_self
  refine ⟨r.peer.1.trans (by cases p <;> rfl), (linkMap p).peer,peerEdge p,?_⟩
  dsimp only
  rw [base]
  refine ⟨r.peer.2.1, by rw [off,pc]; omega, subvalid g.code fits, ?_, ?_, ?_,
    grant _ _ fits, ?_⟩
  · intro x hx hy
    exact g.stateApart (by simp [mem] : b.code p ∈ _) x hx (submem fits hy)
  · intro x hx hy
    exact g.answerApart (by simp [mem] : b.code p ∈ _) x hx (submem fits hy)
  · intro x hx hy
    exact g.stackApart mem x (submem g.innerStack hx) (submem fits hy)
  · have h := imageWindow (d := 0) (window := text) image (by simpa using peerBytes p)
    rw [show b.entry + BitVec.ofNat 64 0 = b.entry by simp] at h
    exact h

theorem peerInside (g : Geometry p b) : (b.code p).Contains (b.resume p) := by
  rw [peerResume, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply g.site (d := peerOff p + p.callLength)
  change _ < (fetchImage p).length
  cases p <;> decide +kernel

end Quic.OnMaxStreamData.Registered

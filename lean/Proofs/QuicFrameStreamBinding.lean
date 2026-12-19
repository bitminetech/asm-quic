import Proofs.QuicFrameStreamSaving

namespace Quic.FrameStream.Registered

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

def receiverOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 224
  | .linuxRV => 186
  | _ => 226

theorem receiverCall (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) :
    c.receiver.actualCall = b.entry + BitVec.ofNat 64 (receiverOff p) := by
  have h : (linkMap p).receiver.site = (linkMap p).entry + BitVec.ofNat 64 (receiverOff p) := by
    cases p <;> decide +kernel
  rw [c.receiver.callIdentity,e.entry,l.entryIdentity,link,r.receiver.2.1,r.receiver.2.2,h]
  ac_rfl

theorem receiverResume (b : Buffers) (p : Profile) :
    b.resume p = b.entry + BitVec.ofNat 64 (receiverOff p) + BitVec.ofNat 64 p.callLength := by
  rw [BitVec.add_assoc]
  cases p <;> rfl

def window (e : Edge) := e.setup ++ e.call ++ e.resume

def startOff : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 208
  | .linuxRV => 176
  | _ => 210

theorem receiverEdge (p : Profile) :
    (linkMap p).receiver ∈ (OnStreamFrame.Registered.linkMap p).incoming := by
  cases p <;> exact List.mem_cons_self

theorem receiverSize (p : Profile) :
    startOff p + (window (linkMap p).receiver).length ≤ (fetchImage p).length ∧
    receiverOff p < startOff p + (window (linkMap p).receiver).length := by
  cases p <;> decide +kernel

theorem receiverBytes (p : Profile) :
    window (linkMap p).receiver = ((fetchImage p).drop (startOff p)).take (window (linkMap p).receiver).length := by
  cases p <;> decide +kernel

theorem Geometry.stackEq (g : Geometry p b) :
    b.inner.stackBase p = b.stackBase p := by
  simp only [OnStreamFrame.Registered.Buffers.stackBase,g.receiverStack,Buffers.childSP,
    Buffers.fp,Buffers.stackBase,writable,BitVec.ofNat_add,BitVec.sub_sub]

theorem Geometry.innerStack (g : Geometry p b) :
    inside (b.stack p) (b.inner.stackBase p) (OnStreamFrame.Registered.writable p + p.stack) := by
  rw [g.stackEq]
  simp only [inside,Buffers.stack,writable]
  omega

theorem Geometry.innerScratch (g : Geometry p b) :
    inside (b.scratch p) (b.inner.stackBase p) (OnStreamFrame.Registered.writable p) := by
  rw [g.stackEq]
  simp only [inside,Buffers.scratch,writable]
  omega

theorem receiverBinding {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (g : Geometry p b) (e : Located l c b) (r : Resolved l c)
    (link : l.linkedEntry = (linkMap p).entry) (image : readsImage read b.entry (fetchImage p))
    (grant : ∀ v n, inside (b.code p) v n → exec v n) :
    OnStreamFrame.Registered.callerBinding c.receiver b.inner read exec := by
  have off : startOff p + (linkMap p).receiver.setup.length = receiverOff p := by cases p <;> rfl
  have loc := receiverCall e r link
  have base : c.receiver.actualCall - BitVec.ofNat 64 (linkMap p).receiver.setup.length =
      b.entry + BitVec.ofNat 64 (startOff p) := by
    rw [loc,← off,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_sub_cancel]
  let text := window (linkMap p).receiver
  have fits : inside (b.code p) (b.entry + BitVec.ofNat 64 (startOff p)) text.length :=
    inside_offset g.code (d := startOff p) (receiverSize p).1 (by cases p <;> decide)
  have pc : c.receiver.actualCall.toNat = b.entry.toNat + receiverOff p := by
    rw [loc]
    exact offset_nat g.code (w := 1) (Nat.le_trans (receiverSize p).2 (receiverSize p).1) (by decide)
  have mem : b.code p ∈ b.images p := List.mem_cons_self
  refine ⟨r.receiver.1.trans (by cases p <;> rfl), (linkMap p).receiver,receiverEdge p,?_⟩
  dsimp only
  rw [base]
  refine ⟨r.receiver.2.1, by rw [pc]; omega, subvalid g.code fits, ?_, ?_, ?_,
    grant _ _ fits, ?_⟩
  · intro x hx hy
    exact g.stateApart (by simp [mem] : b.code p ∈ _) x hx (submem fits hy)
  · intro x hx hy
    exact g.answerApart (by simp [mem] : b.code p ∈ _) x hx (submem fits hy)
  · intro x hx hy
    exact g.stackApart mem x (submem g.innerStack hx) (submem fits hy)
  · exact imageWindow (d := startOff p) (window := text) image (receiverBytes p)

theorem receiverInside (g : Geometry p b) : (b.code p).Contains (b.resume p) := by
  rw [receiverResume, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply g.site (d := receiverOff p + p.callLength)
  change _ < (fetchImage p).length
  cases p <;> decide +kernel

end Quic.FrameStream.Registered

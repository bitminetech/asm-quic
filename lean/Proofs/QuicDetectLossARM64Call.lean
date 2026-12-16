import Proofs.QuicDetectLossEdges
import Proofs.QuicDetectLossARM64Reject
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



def AtSite (a : Invocation os) (s : State) (off : Nat) := s.pc = (buffers a).entry + BitVec.ofNat 64 off

def callOffset (k : Site) := k.offset .linuxArm
def resumeOffset (k : Site) := k.resume .linuxArm
def childEntry (p : Buffers) (k : Site) := p.entry + BitVec.ofNat 64 (k.target .linuxArm)
def linkPC (p : Buffers) (k : Site) := p.entry + BitVec.ofNat 64 (resumeOffset k)

theorem destination {d : Children l} (h : Bound d p) (k : Site) :
    (d.load k).actualEntry = childEntry p k := by
  rw [h.dest]
  cases os <;> rfl

theorem continuation_eq {d : Children l} (h : Bound d p) (k : Site) :
    continuation (d.load k) = linkPC p k := by
  rw [h.ret]
  cases os <;> rfl

def launch (p : Buffers) (k : Site) (s : State) : State :=
  (s.writeReg64 (.gpr 30) (linkPC p k)).setPC (childEntry p k)

def callEvent (p : Buffers) (k : Site) : Event :=
  ⟨p.entry + BitVec.ofNat 64 (callOffset k),4,[]⟩

theorem launch_run (e : Loaded l a) (h : Control a s)
    (k : Site) (pc : AtSite a s (callOffset k)) :
    Steps (buffers a).entry [callEvent (buffers a) k] s (launch (buffers a) k s) := by
  let p := buffers a
  cases k with
  | space =>
    have loc : s.pc = p.entry + 68 := pc
    have path := scalarStep (s := s) ⟨17,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 17))
    have eq : scalar s 17 = launch p .space s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (-4884#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | record =>
    have loc : s.pc = p.entry + 252 := pc
    have path := scalarStep (s := s) ⟨63,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 63))
    have eq : scalar s 63 = launch p .record s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (-2972#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | retire =>
    have loc : s.pc = p.entry + 532 := pc
    have path := scalarStep (s := s) ⟨133,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 133))
    have eq : scalar s 133 = launch p .retire s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (-2852#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | congestion =>
    have loc : s.pc = p.entry + 560 := pc
    have path := scalarStep (s := s) ⟨140,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 140))
    have eq : scalar s 140 = launch p .congestion s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + 224) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | persistent =>
    have loc : s.pc = p.entry + 580 := pc
    have path := scalarStep (s := s) ⟨145,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 145))
    have eq : scalar s 145 = launch p .persistent s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + 1420) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path

theorem child_sp (p : Buffers) (os : OS) :
    p.childSP os.profile = frame p := by cases os <;> exact BitVec.sub_zero _


theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,by simp only [buffers,e.caller],e.geometry.codeValid⟩

end Quic.DetectLoss.Machine.ARM64

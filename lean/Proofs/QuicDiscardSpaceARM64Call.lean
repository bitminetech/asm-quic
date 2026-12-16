import Proofs.QuicDiscardSpaceEdges
import Proofs.QuicDiscardSpaceARM64Evaluation
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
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


theorem launch_run (a : Invocation os) (s : State) (loaded : HasImage (buffers a).entry s.mem)
    (running : s.status = .Running) (k : Site) (pc : AtSite a s (callOffset k)) :
    Steps (buffers a).entry [callEvent (buffers a) k] s (launch (buffers a) k s) := by
  let p := buffers a
  cases k with
  | space =>
    have loc : s.pc = p.entry + 52 := pc
    have path := scalarStep (s := s) ⟨13,by decide⟩ loaded running loc trivial
      (.stop (scalar s 13))
    have eq : scalar s 13 = launch p .space s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (-964#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | records =>
    have loc : s.pc = p.entry + 92 := pc
    have path := scalarStep (s := s) ⟨23,by decide⟩ loaded running loc trivial
      (.stop (scalar s 23))
    have eq : scalar s 23 = launch p .records s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (1812#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | tx =>
    have loc : s.pc = p.entry + 112 := pc
    have path := scalarStep (s := s) ⟨28,by decide⟩ loaded running loc trivial
      (.stop (scalar s 28))
    have eq : scalar s 28 = launch p .tx s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (-40016#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | rx =>
    have loc : s.pc = p.entry + 132 := pc
    have path := scalarStep (s := s) ⟨33,by decide⟩ loaded running loc trivial
      (.stop (scalar s 33))
    have eq : scalar s 33 = launch p .rx s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (-40036#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | timer =>
    have loc : s.pc = p.entry + 184 := pc
    have path := scalarStep (s := s) ⟨46,by decide⟩ loaded running loc trivial
      (.stop (scalar s 46))
    have eq : scalar s 46 = launch p .timer s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (4568#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path

end Quic.DiscardSpace.Machine.ARM64

import Proofs.QuicConfirmEdges
import Proofs.QuicConfirmARM64Evaluation
import Proofs.QuicConfirmGeometry

namespace Quic.Confirm.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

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
  | discard =>
    have loc : s.pc = p.entry + 68 := pc
    have path := scalarStep (s := s) ⟨17,by decide⟩ loaded running loc trivial
      (.stop (scalar s 17))
    have eq : scalar s 17 = launch p .discard s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (-292#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | tls =>
    have loc : s.pc = p.entry + 88 := pc
    have path := scalarStep (s := s) ⟨22,by decide⟩ loaded running loc trivial
      (.stop (scalar s 22))
    have eq : scalar s 22 = launch p .tls s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + (-40216#64)) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path

end Quic.Confirm.Machine.ARM64

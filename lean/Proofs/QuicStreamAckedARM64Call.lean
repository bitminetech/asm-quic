import Proofs.QuicStreamAckedInvoke
import Proofs.QuicStreamAckedARM64Packet
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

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
    (k : Site) (pc : Located a s (callOffset k)) :
    Steps (buffers a).entry [callEvent (buffers a) k] s (launch (buffers a) k s) := by
  let p := buffers a
  cases k with
  | insert =>
    have loc : s.pc = p.entry + 100 := pc
    have path := scalarStep (s := s) ⟨25,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 25))
    have eq : scalar s 25 = launch p .insert s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + 572) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | replace =>
    have loc : s.pc = p.entry + 176 := pc
    have path := scalarStep (s := s) ⟨44,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 44))
    have eq : scalar s 44 = launch p .replace s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + 496) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | drain =>
    have loc : s.pc = p.entry + 188 := pc
    have path := scalarStep (s := s) ⟨47,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 47))
    have eq : scalar s 47 = launch p .drain s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + 68) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | retry =>
    have loc : s.pc = p.entry + 208 := pc
    have path := scalarStep (s := s) ⟨52,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 52))
    have eq : scalar s 52 = launch p .retry s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + 288) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path
  | advance =>
    have loc : s.pc = p.entry + 224 := pc
    have path := scalarStep (s := s) ⟨56,by decide⟩ (h.image e) h.running loc trivial
      (.stop (scalar s 56))
    have eq : scalar s 56 = launch p .advance s := by
      change (s.writeReg64 (.gpr 30) (s.pc + 4)).setPC (s.pc + 32) = _
      rw [loc,BitVec.add_assoc,BitVec.add_assoc]; rfl
    rw [eq] at path
    exact path

end Quic.StreamAcked.ARM64

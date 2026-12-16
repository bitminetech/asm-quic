import Proofs.QuicDetectLossEdges
import Proofs.QuicDetectLossX86Reject
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def AtSite (a : Invocation os) (s : Cpu) (off : Nat) := s.rip = addr (buffers a).entry off

def callOffset (k : Site) := k.offset .linuxX86
def resumeOffset (k : Site) := k.resume .linuxX86
def childEntry (p : Buffers) (k : Site) := p.entry + BitVec.ofNat 64 (k.target .linuxX86)
def linkPC (p : Buffers) (k : Site) := p.entry + BitVec.ofNat 64 (resumeOffset k)

theorem destination {d : Children l} (h : Bound d p) (k : Site) :
    (d.load k).actualEntry = childEntry p k := by
  rw [h.dest]
  cases os <;> rfl

theorem continuation_eq {d : Children l} (h : Bound d p) (k : Site) :
    continuation (d.load k) = linkPC p k := by
  rw [h.ret]
  cases os <;> rfl

def launch (p : Buffers) (k : Site) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (frame p - 8)
           rip := childEntry p k
           mem := s.mem.writeSize .q (frame p - 8) (linkPC p k) }

def callEvent (p : Buffers) (k : Site) : Event :=
  ⟨addr p.entry (callOffset k),5,[(.write,frame p - 8,8)]⟩

theorem launch_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (k : Site) (pc : AtSite a s (callOffset k)) :
    Steps (buffers a).entry [callEvent (buffers a) k] s (launch (buffers a) k s) := by
  let p := buffers a
  cases k with
  | space =>
    have path := scalarStep (s := s) 55 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (by intro bad; exact False.elim ((by decide : (55 : Nat) ≠ 708) bad))
      (.stop (scalar p.entry s 55))
    simp only [scalar,observe,h.sp] at path
    exact path
  | record =>
    have path := scalarStep (s := s) 327 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (by intro bad; exact False.elim ((by decide : (327 : Nat) ≠ 708) bad))
      (.stop (scalar p.entry s 327))
    simp only [scalar,observe,h.sp] at path
    exact path
  | retire =>
    have path := scalarStep (s := s) 626 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (by intro bad; exact False.elim ((by decide : (626 : Nat) ≠ 708) bad))
      (.stop (scalar p.entry s 626))
    simp only [scalar,observe,h.sp] at path
    exact path
  | congestion =>
    have path := scalarStep (s := s) 659 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (by intro bad; exact False.elim ((by decide : (659 : Nat) ≠ 708) bad))
      (.stop (scalar p.entry s 659))
    simp only [scalar,observe,h.sp] at path
    exact path
  | persistent =>
    have path := scalarStep (s := s) 680 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (by intro bad; exact False.elim ((by decide : (680 : Nat) ≠ 708) bad))
      (.stop (scalar p.entry s 680))
    simp only [scalar,observe,h.sp] at path
    exact path

theorem child_sp (p : Buffers) (os : OS) :
    p.childSP os.profile = frame p - 8 := by cases os <;> rfl

theorem child_scope (g : Geometry os.profile p) :
    inside (p.stackWrite os.profile) (frame p - 8) 8 := by
  have fit := g.child_area
  rw [child_sp,show os.profile.stack = 8 by cases os <;> rfl] at fit
  exact fit


theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,by simp only [buffers,e.caller],e.geometry.codeValid⟩

end Quic.DetectLoss.Machine.X86_64

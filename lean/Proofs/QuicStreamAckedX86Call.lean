import Proofs.QuicStreamAckedInvoke
import Proofs.QuicStreamAckedX86Packet
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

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
    (k : Site) (pc : Located a s (callOffset k)) :
    Steps (buffers a).entry [callEvent (buffers a) k] s (launch (buffers a) k s) := by
  let p := buffers a
  cases k with
  | insert =>
    have path := scalarStep (s := s) 93 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (93 : Nat) ≠ 222) bad))
      (.stop (scalar p.entry s 93))
    simp only [scalar,observe,h.sp] at path
    exact path
  | replace =>
    have path := scalarStep (s := s) 151 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (151 : Nat) ≠ 222) bad))
      (.stop (scalar p.entry s 151))
    simp only [scalar,observe,h.sp] at path
    exact path
  | drain =>
    have path := scalarStep (s := s) 166 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (166 : Nat) ≠ 222) bad))
      (.stop (scalar p.entry s 166))
    simp only [scalar,observe,h.sp] at path
    exact path
  | retry =>
    have path := scalarStep (s := s) 188 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (188 : Nat) ≠ 222) bad))
      (.stop (scalar p.entry s 188))
    simp only [scalar,observe,h.sp] at path
    exact path
  | advance =>
    have path := scalarStep (s := s) 205 (by decide) (h.image e) pc h.running (canonical_code e)
      targets.add targets.advance targets.lost
      (by intro bad; exact False.elim ((by decide : (205 : Nat) ≠ 222) bad))
      (.stop (scalar p.entry s 205))
    simp only [scalar,observe,h.sp] at path
    exact path

end Quic.StreamAcked.X86_64

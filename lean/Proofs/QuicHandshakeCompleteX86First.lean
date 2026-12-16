import Proofs.QuicHandshakeCompleteX86Scalar
import Proofs.QuicHandshakeCompleteX86Spill
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


def firstTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 0,1,[(.write,slot p 48,8)]⟩,
   ⟨addr p.entry 1,1,[(.write,slot p 40,8)]⟩,
   ⟨addr p.entry 2,4,[]⟩]

def first (base : Address) (s : Cpu) :=
  (scalar base (scalar base (scalar base s 0) 1) 2)

theorem first_run (e : Loaded l a) :
    let p := buffers a
    let s := a.initial
    let u := first p.entry s
    Steps p.entry (firstTrace p) s u ∧
    u.rip = addr p.entry 6 ∧ u.regs.rsp = frame p ∧ u.ms = none ∧
    u.mem = save p s s.mem := by
  let p := buffers a
  let b := p.entry
  let s := a.initial
  have g : Geometry os.profile p := e.geometry
  have image : readsImage s.mem.read p.entry x86Image := by
    simpa only [p,buffers,e.caller] using e.wrapperImage
  have pc : s.rip = addr p.entry 0 := by
    simpa [addr, Quic.HeapFree.X86_64.addr, p,buffers,e.caller] using e.pc
  have canonical := canonical_code e
  let m1 := s.mem.writeSize .q (slot p 48) s.regs.rbx
  let m2 := m1.writeSize .q (slot p 40) s.regs.rbp
  let s0 := scalar b s 0
  have im0 : readsImage s.mem.read p.entry x86Image := by
    exact image
  have sp0 : s.regs.rsp - 8 = slot p 48 := by
    change p.sp - 8 = _
    unfold slot frame
    bv_omega
  have mf1 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m1 :=
    (stack_word g 48 (by decide) s.mem s.regs.rbx)
  have mem0 : s0.mem = m1 := by
    change s.mem.writeSize .q (s.regs.rsp - 8) s.regs.rbx = _
    rw [sp0]
  have r0 : Steps p.entry [⟨addr p.entry 0,1,[(.write,slot p 48,8)]⟩] s s0 := by
    have path := scalarStep (s := s) 0 (by decide) im0 pc e.live canonical
      (by intro h; contradiction) (.stop s0)
    simpa only [observe,sp0] using path
  let s1 := scalar b s0 1
  have im1 : readsImage s0.mem.read p.entry x86Image := by
    rw [mem0]
    exact image_preserved g image mf1
  have sp1 : s0.regs.rsp - 8 = slot p 40 := by
    change p.sp - 8 - 8 = _
    unfold slot frame
    bv_omega
  have mf2 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m2 :=
    mf1.trans (stack_word g 40 (by decide) m1 s.regs.rbp)
  have mem1 : s1.mem = m2 := by
    change s0.mem.writeSize .q (s0.regs.rsp - 8) s.regs.rbp = _
    rw [mem0, sp1]
  have r1 : Steps p.entry [⟨addr p.entry 1,1,[(.write,slot p 40,8)]⟩] s0 s1 := by
    have path := scalarStep (s := s0) 1 (by decide) im1 rfl e.live canonical
      (by intro h; contradiction) (.stop s1)
    simpa only [observe,sp1] using path
  let s2 := scalar b s1 2
  have im10 : readsImage s1.mem.read p.entry x86Image := by
    rw [mem1]
    exact image_preserved g image mf2
  have adjust (u : Cpu) : (scalar b u 2).mem = u.mem ∧
      (scalar b u 2).regs.rsp = u.regs.rsp - 40 ∧
      (scalar b u 2).rip = addr b 6 ∧ (scalar b u 2).ms = u.ms := ⟨rfl,rfl,rfl,rfl⟩
  have mem10 : s2.mem = m2 := (adjust s1).1.trans mem1
  have r10 : Steps p.entry [⟨addr p.entry 2,4,[]⟩] s1 s2 := by
    have path := scalarStep (s := s1) 2 (by decide) im10 rfl e.live canonical
      (by intro h; contradiction) (.stop s2)
    simpa only [observe] using path
  have goal : s2.regs.rsp = frame p := by
    rw [show s2.regs.rsp = s1.regs.rsp - 40 from (adjust s1).2.1]
    change (s0.regs.rsp - 8) - 40 = _
    rw [sp1]
    unfold slot frame
    bv_omega
  exact ⟨r0.append (r1.append r10), (adjust s1).2.2.1,
    goal, (adjust s1).2.2.2.trans e.live, mem10⟩

end Quic.HandshakeComplete.Machine.X86_64

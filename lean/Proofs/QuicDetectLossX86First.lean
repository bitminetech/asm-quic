import Proofs.QuicDetectLossX86Spill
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


def firstTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 0,1,[(.write,slot p 160,8)]⟩,
   ⟨addr p.entry 1,1,[(.write,slot p 152,8)]⟩,
   ⟨addr p.entry 2,2,[(.write,slot p 144,8)]⟩,
   ⟨addr p.entry 4,2,[(.write,slot p 136,8)]⟩,
   ⟨addr p.entry 6,2,[(.write,slot p 128,8)]⟩,
   ⟨addr p.entry 8,2,[(.write,slot p 120,8)]⟩,
   ⟨addr p.entry 10,4,[]⟩]

def first (base : Address) (s : Cpu) :=
  (scalar base (scalar base (scalar base (scalar base (scalar base (scalar base (scalar base s 0) 1) 2) 4) 6) 8) 10)

theorem first_run (e : Loaded l a) (targets : Targets (buffers a)) :
    let p := buffers a
    let s := a.initial
    let u := first p.entry s
    Steps p.entry (firstTrace p) s u ∧
    u.rip = addr p.entry 14 ∧ u.regs.rsp = frame p ∧ u.ms = none ∧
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
  let m1 := s.mem.writeSize .q (slot p 160) s.regs.rbx
  let m2 := m1.writeSize .q (slot p 152) s.regs.rbp
  let m3 := m2.writeSize .q (slot p 144) s.regs.r12
  let m4 := m3.writeSize .q (slot p 136) s.regs.r13
  let m5 := m4.writeSize .q (slot p 128) s.regs.r14
  let m6 := m5.writeSize .q (slot p 120) s.regs.r15
  let s0 := scalar b s 0
  have im0 : readsImage s.mem.read p.entry x86Image := by
    exact image
  have sp0 : s.regs.rsp - 8 = slot p 160 := by
    change p.sp - 8 = _
    unfold slot frame
    bv_omega
  have mf1 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m1 :=
    (stack_word g 160 (by decide) s.mem s.regs.rbx)
  have mem0 : s0.mem = m1 := by
    change s.mem.writeSize .q (s.regs.rsp - 8) s.regs.rbx = _
    rw [sp0]
  have r0 : Steps p.entry [⟨addr p.entry 0,1,[(.write,slot p 160,8)]⟩] s s0 := by
    have path := scalarStep (s := s) 0 (by decide) im0 pc e.live canonical
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction) (.stop s0)
    simpa only [observe,sp0] using path
  let s1 := scalar b s0 1
  have im1 : readsImage s0.mem.read p.entry x86Image := by
    rw [mem0]
    exact image_preserved g image mf1
  have sp1 : s0.regs.rsp - 8 = slot p 152 := by
    change p.sp - 8 - 8 = _
    unfold slot frame
    bv_omega
  have mf2 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m2 :=
    mf1.trans (stack_word g 152 (by decide) m1 s.regs.rbp)
  have mem1 : s1.mem = m2 := by
    change s0.mem.writeSize .q (s0.regs.rsp - 8) s.regs.rbp = _
    rw [mem0, sp1]
  have r1 : Steps p.entry [⟨addr p.entry 1,1,[(.write,slot p 152,8)]⟩] s0 s1 := by
    have path := scalarStep (s := s0) 1 (by decide) im1 rfl e.live canonical
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction) (.stop s1)
    simpa only [observe,sp1] using path
  let s2 := scalar b s1 2
  have im2 : readsImage s1.mem.read p.entry x86Image := by
    rw [mem1]
    exact image_preserved g image mf2
  have sp2 : s1.regs.rsp - 8 = slot p 144 := by
    change p.sp - 8 - 8 - 8 = _
    unfold slot frame
    bv_omega
  have mf3 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m3 :=
    mf2.trans (stack_word g 144 (by decide) m2 s.regs.r12)
  have mem2 : s2.mem = m3 := by
    change s1.mem.writeSize .q (s1.regs.rsp - 8) s.regs.r12 = _
    rw [mem1, sp2]
  have r2 : Steps p.entry [⟨addr p.entry 2,2,[(.write,slot p 144,8)]⟩] s1 s2 := by
    have path := scalarStep (s := s1) 2 (by decide) im2 rfl e.live canonical
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction) (.stop s2)
    simpa only [observe,sp2] using path
  let s3 := scalar b s2 4
  have im3 : readsImage s2.mem.read p.entry x86Image := by
    rw [mem2]
    exact image_preserved g image mf3
  have sp3 : s2.regs.rsp - 8 = slot p 136 := by
    change p.sp - 8 - 8 - 8 - 8 = _
    unfold slot frame
    bv_omega
  have mf4 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m4 :=
    mf3.trans (stack_word g 136 (by decide) m3 s.regs.r13)
  have mem3 : s3.mem = m4 := by
    change s2.mem.writeSize .q (s2.regs.rsp - 8) s.regs.r13 = _
    rw [mem2, sp3]
  have r3 : Steps p.entry [⟨addr p.entry 4,2,[(.write,slot p 136,8)]⟩] s2 s3 := by
    have path := scalarStep (s := s2) 4 (by decide) im3 rfl e.live canonical
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction) (.stop s3)
    simpa only [observe,sp3] using path
  let s4 := scalar b s3 6
  have im4 : readsImage s3.mem.read p.entry x86Image := by
    rw [mem3]
    exact image_preserved g image mf4
  have sp4 : s3.regs.rsp - 8 = slot p 128 := by
    change p.sp - 8 - 8 - 8 - 8 - 8 = _
    unfold slot frame
    bv_omega
  have mf5 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m5 :=
    mf4.trans (stack_word g 128 (by decide) m4 s.regs.r14)
  have mem4 : s4.mem = m5 := by
    change s3.mem.writeSize .q (s3.regs.rsp - 8) s.regs.r14 = _
    rw [mem3, sp4]
  have r4 : Steps p.entry [⟨addr p.entry 6,2,[(.write,slot p 128,8)]⟩] s3 s4 := by
    have path := scalarStep (s := s3) 6 (by decide) im4 rfl e.live canonical
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction) (.stop s4)
    simpa only [observe,sp4] using path
  let s5 := scalar b s4 8
  have im5 : readsImage s4.mem.read p.entry x86Image := by
    rw [mem4]
    exact image_preserved g image mf5
  have sp5 : s4.regs.rsp - 8 = slot p 120 := by
    change p.sp - 8 - 8 - 8 - 8 - 8 - 8 = _
    unfold slot frame
    bv_omega
  have mf6 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m6 :=
    mf5.trans (stack_word g 120 (by decide) m5 s.regs.r15)
  have mem5 : s5.mem = m6 := by
    change s4.mem.writeSize .q (s4.regs.rsp - 8) s.regs.r15 = _
    rw [mem4, sp5]
  have r5 : Steps p.entry [⟨addr p.entry 8,2,[(.write,slot p 120,8)]⟩] s4 s5 := by
    have path := scalarStep (s := s4) 8 (by decide) im5 rfl e.live canonical
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction) (.stop s5)
    simpa only [observe,sp5] using path
  let s6 := scalar b s5 10
  have im10 : readsImage s5.mem.read p.entry x86Image := by
    rw [mem5]
    exact image_preserved g image mf6
  have adjust (u : Cpu) : (scalar b u 10).mem = u.mem ∧
      (scalar b u 10).regs.rsp = u.regs.rsp - 120 ∧
      (scalar b u 10).rip = addr b 14 ∧ (scalar b u 10).ms = u.ms := ⟨rfl,rfl,rfl,rfl⟩
  have mem10 : s6.mem = m6 := (adjust s5).1.trans mem5
  have r10 : Steps p.entry [⟨addr p.entry 10,4,[]⟩] s5 s6 := by
    have path := scalarStep (s := s5) 10 (by decide) im10 rfl e.live canonical
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction) (.stop s6)
    simpa only [observe] using path
  have goal : s6.regs.rsp = frame p := by
    rw [show s6.regs.rsp = s5.regs.rsp - 120 from (adjust s5).2.1]
    change (s4.regs.rsp - 8) - 120 = _
    rw [sp5]
    unfold slot frame
    bv_omega
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5.append r10))))), (adjust s5).2.2.1,
    goal, (adjust s5).2.2.2.trans e.live, mem10⟩

end Quic.DetectLoss.Machine.X86_64

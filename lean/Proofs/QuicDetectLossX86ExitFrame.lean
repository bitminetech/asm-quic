import Proofs.QuicDetectLossX86Control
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
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.HeapFree.X86_64 (ambient preserved)

structure Returned (a : Invocation os) (s : Cpu) : Prop where
  pc : s.rip = (buffers a).ret
  result : s.regs.rax = status a.input.x
  sp : s.regs.rsp = a.initial.regs.rsp + 8
  live : s.ms = none
  other : ambient s = ambient a.initial
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

def returnTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 694,4,[]⟩,
   ⟨addr p.entry 698,2,[(.read,slot p 120,8)]⟩,
   ⟨addr p.entry 700,2,[(.read,slot p 128,8)]⟩,
   ⟨addr p.entry 702,2,[(.read,slot p 136,8)]⟩,
   ⟨addr p.entry 704,2,[(.read,slot p 144,8)]⟩,
   ⟨addr p.entry 706,1,[(.read,slot p 152,8)]⟩,
   ⟨addr p.entry 707,1,[(.read,slot p 160,8)]⟩,
   ⟨addr p.entry 708,1,[(.read,slot p 168,8)]⟩]

theorem return_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 694)
    (value : s.regs.rax = status a.input.x) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s694 : Cpu := {s with
    regs := {s.regs with rsp := s.regs.rsp + 120}
    flags := Flags.add .q s.regs.rsp 120 s.flags
    rip := addr p.entry 698}
  let s698 : Cpu := {s694 with
    regs := {s694.regs with rsp := s694.regs.rsp + 8, r15 := s.mem.readSize .q s694.regs.rsp}
    rip := addr p.entry 700}
  let s700 : Cpu := {s698 with
    regs := {s698.regs with rsp := s698.regs.rsp + 8, r14 := s.mem.readSize .q s698.regs.rsp}
    rip := addr p.entry 702}
  let s702 : Cpu := {s700 with
    regs := {s700.regs with rsp := s700.regs.rsp + 8, r13 := s.mem.readSize .q s700.regs.rsp}
    rip := addr p.entry 704}
  let s704 : Cpu := {s702 with
    regs := {s702.regs with rsp := s702.regs.rsp + 8, r12 := s.mem.readSize .q s702.regs.rsp}
    rip := addr p.entry 706}
  let s706 : Cpu := {s704 with
    regs := {s704.regs with rsp := s704.regs.rsp + 8, rbp := s.mem.readSize .q s704.regs.rsp}
    rip := addr p.entry 707}
  let s707 : Cpu := {s706 with
    regs := {s706.regs with rsp := s706.regs.rsp + 8, rbx := s.mem.readSize .q s706.regs.rsp}
    rip := addr p.entry 708}
  let s708 : Cpu := {s707 with
    regs := {s707.regs with rsp := s707.regs.rsp + 8}
    rip := s.mem.readSize .q s707.regs.rsp}
  have image := h.image e
  have code := canonical_code e
  have sp694 : s694.regs.rsp = slot p 120 := by
    change s.regs.rsp + 120 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp698 : s698.regs.rsp = slot p 128 := by
    change s.regs.rsp + 120 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp700 : s700.regs.rsp = slot p 136 := by
    change s.regs.rsp + 120 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp702 : s702.regs.rsp = slot p 144 := by
    change s.regs.rsp + 120 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp704 : s704.regs.rsp = slot p 152 := by
    change s.regs.rsp + 120 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp706 : s706.regs.rsp = slot p 160 := by
    change s.regs.rsp + 120 + 8 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp707 : s707.regs.rsp = slot p 168 := by
    change s.regs.rsp + 120 + 8 + 8 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have returning : s707.mem.readSize .q s707.regs.rsp = p.ret := by
    rw [sp707]; exact h.saved.link
  have canonicalRet : canonical (s707.mem.readSize .q s707.regs.rsp) = true := by
    rw [returning,e.returning]
    exact e.canonicalReturn
  have reached : Steps p.entry (returnTrace p) s s708 := by
    have run :=
      scalarStep (s := s) 694 (by decide) image pc h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
      (scalarStep (s := s694) 698 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
      (scalarStep (s := s698) 700 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
      (scalarStep (s := s700) 702 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
      (scalarStep (s := s702) 704 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
      (scalarStep (s := s704) 706 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
      (scalarStep (s := s706) 707 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h; contradiction)
      (scalarStep (s := s707) 708 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent (fun _ => canonicalRet) (.stop s708))))))))
    simpa only [returnTrace,observe,sp694,sp698,sp700,sp702,sp704,sp706,sp707] using run
  refine ⟨s708,reached,⟨returning,value,?_,h.running,h.fixed,?_,h.writes⟩,rfl⟩
  · change s707.regs.rsp + 8 = p.sp + 8
    rw [sp707]
    unfold slot frame
    bv_omega
  · intro j hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · change s.mem.readSize .q s706.regs.rsp = _
      rw [sp706]
      exact h.saved.savedrbx
    · change s.mem.readSize .q s704.regs.rsp = _
      rw [sp704]
      exact h.saved.savedrbp
    · change s.mem.readSize .q s702.regs.rsp = _
      rw [sp702]
      exact h.saved.savedr12
    · change s.mem.readSize .q s700.regs.rsp = _
      rw [sp700]
      exact h.saved.savedr13
    · change s.mem.readSize .q s698.regs.rsp = _
      rw [sp698]
      exact h.saved.savedr14
    · change s.mem.readSize .q s694.regs.rsp = _
      rw [sp694]
      exact h.saved.savedr15

end Quic.DetectLoss.Machine.X86_64
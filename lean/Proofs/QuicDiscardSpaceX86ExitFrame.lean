import Proofs.QuicDiscardSpaceX86Test
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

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
  result : s.regs.rax = 0
  sp : s.regs.rsp = a.initial.regs.rsp + 8
  live : s.ms = none
  other : ambient s = ambient a.initial
  regs : ∀ j, preserved j → s.regs.get j = a.initial.regs.get j
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

def returnTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 243,4,[]⟩,
   ⟨addr p.entry 247,2,[(.read,slot p 56,8)]⟩,
   ⟨addr p.entry 249,2,[(.read,slot p 64,8)]⟩,
   ⟨addr p.entry 251,2,[(.read,slot p 72,8)]⟩,
   ⟨addr p.entry 253,2,[(.read,slot p 80,8)]⟩,
   ⟨addr p.entry 255,1,[(.read,slot p 88,8)]⟩,
   ⟨addr p.entry 256,1,[(.read,slot p 96,8)]⟩,
   ⟨addr p.entry 257,1,[(.read,slot p 104,8)]⟩]

theorem return_run (e : Loaded l a) (h : Control a s)
    (pc : s.rip = addr (buffers a).entry 243)
    (value : s.regs.rax = 0) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s694 : Cpu := {s with
    regs := {s.regs with rsp := s.regs.rsp + 56}
    flags := Flags.add .q s.regs.rsp 56 s.flags
    rip := addr p.entry 247}
  let s698 : Cpu := {s694 with
    regs := {s694.regs with rsp := s694.regs.rsp + 8, r15 := s.mem.readSize .q s694.regs.rsp}
    rip := addr p.entry 249}
  let s700 : Cpu := {s698 with
    regs := {s698.regs with rsp := s698.regs.rsp + 8, r14 := s.mem.readSize .q s698.regs.rsp}
    rip := addr p.entry 251}
  let s702 : Cpu := {s700 with
    regs := {s700.regs with rsp := s700.regs.rsp + 8, r13 := s.mem.readSize .q s700.regs.rsp}
    rip := addr p.entry 253}
  let s704 : Cpu := {s702 with
    regs := {s702.regs with rsp := s702.regs.rsp + 8, r12 := s.mem.readSize .q s702.regs.rsp}
    rip := addr p.entry 255}
  let s706 : Cpu := {s704 with
    regs := {s704.regs with rsp := s704.regs.rsp + 8, rbp := s.mem.readSize .q s704.regs.rsp}
    rip := addr p.entry 256}
  let s707 : Cpu := {s706 with
    regs := {s706.regs with rsp := s706.regs.rsp + 8, rbx := s.mem.readSize .q s706.regs.rsp}
    rip := addr p.entry 257}
  let s708 : Cpu := {s707 with
    regs := {s707.regs with rsp := s707.regs.rsp + 8}
    rip := s.mem.readSize .q s707.regs.rsp}
  have image := h.image e
  have code := canonical_code e
  have sp694 : s694.regs.rsp = slot p 56 := by
    change s.regs.rsp + 56 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp698 : s698.regs.rsp = slot p 64 := by
    change s.regs.rsp + 56 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp700 : s700.regs.rsp = slot p 72 := by
    change s.regs.rsp + 56 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp702 : s702.regs.rsp = slot p 80 := by
    change s.regs.rsp + 56 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp704 : s704.regs.rsp = slot p 88 := by
    change s.regs.rsp + 56 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp706 : s706.regs.rsp = slot p 96 := by
    change s.regs.rsp + 56 + 8 + 8 + 8 + 8 + 8 = _
    rw [h.sp]
    unfold slot p
    bv_omega
  have sp707 : s707.regs.rsp = slot p 104 := by
    change s.regs.rsp + 56 + 8 + 8 + 8 + 8 + 8 + 8 = _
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
      scalarStep (s := s) 243 (by decide) image pc h.running code
        (fun bad => False.elim ((by decide : 243 ≠ 257) bad))
      (scalarStep (s := s694) 247 (by decide) image rfl h.running code
        (fun bad => False.elim ((by decide : 247 ≠ 257) bad))
      (scalarStep (s := s698) 249 (by decide) image rfl h.running code
        (fun bad => False.elim ((by decide : 249 ≠ 257) bad))
      (scalarStep (s := s700) 251 (by decide) image rfl h.running code
        (fun bad => False.elim ((by decide : 251 ≠ 257) bad))
      (scalarStep (s := s702) 253 (by decide) image rfl h.running code
        (fun bad => False.elim ((by decide : 253 ≠ 257) bad))
      (scalarStep (s := s704) 255 (by decide) image rfl h.running code
        (fun bad => False.elim ((by decide : 255 ≠ 257) bad))
      (scalarStep (s := s706) 256 (by decide) image rfl h.running code
        (fun bad => False.elim ((by decide : 256 ≠ 257) bad))
      (scalarStep (s := s707) 257 (by decide) image rfl h.running code
        (fun _ => canonicalRet) (.stop s708))))))))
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

end Quic.DiscardSpace.Machine.X86_64

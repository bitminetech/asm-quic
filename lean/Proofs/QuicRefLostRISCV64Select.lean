import Proofs.QuicRefLostRISCV64Found
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




structure Selected (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  base : HasWord s 9 ((buffers a).state)
  refPtr : HasWord s 8 (frameRef a)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  scratch : Scratch s
  result : HasWord s 10 (answer a)
  first : getLocal (buffers a) (bytes a s) 0 = answer a

def selectTrace (p : Buffers) : List Event :=
  [event p 182 [(.read,slot p 80,8)],event p 184]

theorem select_run (e : Loaded l a) (h : Found a s)
    {mask : Address} (held : HasWord s 19 mask) :
    ∃ t, Steps (buffers a).entry (selectTrace (buffers a)) s t ∧ Selected a t ∧ HasWord t 19 mask ∧
      AtSite a t (if answer a = 0 then 246 else 186) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 182 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  have scope := (stackScope e 80 (by decide) (by decide)).1
  have fit := (stackFit e.geometry (d := 80) (by decide)).2.2
  have value : mappedBytes (mapping a s) (slot p 80) 8 = answer a :=
    (mappedWord fit (show bytes a s = bytes a s from rfl)).trans h.result
  have rd := one_load8 (src := 2) (dst := 10) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 80 rfl (slot p 80) rfl scope
  dsimp only at rd
  rw [value] at rd
  let u := regStep l.actualEntry 182 s 10 (answer a)
  have cu : At (a := a) l u 184 := rd.2
  have vu : HasWord u 10 (answer a) := word_set (by decide) _
  have branch := one_branch (lhs := 10) (rhs := 0) (target := 246) e cu (by decide)
    .eq 62 _ 0 (by decide) (by decide) vu rfl rfl (pc_relative _ _ rfl) (by decide)
  have obs : observe (address l.actualEntry 182) 182 s = event p 182 [(.read,slot p 80,8)] := by
    have sp : s.regs.get? .x2 = some (frame p) := h.sp
    unfold event
    rw [base]
    simp [observe,reg,sp,slot]
  rw [obs] at rd
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have st : HasWord u 9 p.state := regStep_keeps h.base (by decide) (by decide) (by decide)
  have rf : HasWord u 8 (frameRef a) := regStep_keeps h.refPtr (by decide) (by decide) (by decide)
  dsimp only at branch
  simp only [Quic.HeapFree.RISCV64.Condition.holds,beq_iff_eq,decide_eq_true_eq] at branch
  by_cases miss : answer a = 0
  · simp only [if_pos miss] at branch
    let t := jumpStep l.actualEntry 184 u (address l.actualEntry 246)
    refine ⟨t,?_,⟨⟨jump_keeps sp (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      jump_keeps st (by decide) (by decide),jump_keeps rf (by decide) (by decide),h.stack,
      h.scratch.regStep.jumpStep,jump_keeps vu (by decide) (by decide),h.result⟩,
      jump_keeps (regStep_keeps held (by decide) (by decide) (by decide)) (by decide) (by decide),?_⟩
    · have steps := rd.1.append branch.1
      unfold event at steps
      rw [base] at steps
      unfold selectTrace event
      rw [buffer_entry e]
      exact steps
    · unfold AtSite
      rw [if_pos miss,buffer_entry e]
      exact branch.2.pc
  · simp only [if_neg miss] at branch
    let t := skipStep l.actualEntry 184 u
    refine ⟨t,?_,⟨⟨skip_keeps sp (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      skip_keeps st (by decide) (by decide),skip_keeps rf (by decide) (by decide),h.stack,
      h.scratch.regStep.skipStep,skip_keeps vu (by decide) (by decide),h.result⟩,
      skip_keeps (regStep_keeps held (by decide) (by decide) (by decide)) (by decide) (by decide),?_⟩
    · have steps := rd.1.append branch.1
      unfold event at steps
      rw [base] at steps
      unfold selectTrace event
      rw [buffer_entry e]
      exact steps
    · unfold AtSite
      rw [if_neg miss,buffer_entry e]
      exact branch.2.pc

end Quic.RefLost.RISCV64

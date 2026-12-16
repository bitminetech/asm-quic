import Proofs.QuicRefLostARM64Found
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




structure Selected (a : Invocation os) (s : State) : Prop extends Control a s where
  base : reg s 19 = (buffers a).state
  refPtr : reg s 20 = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  result : reg s 0 = answer a
  first : getLocal (buffers a) s.mem 0 = answer a

def selectTrace (p : Buffers) : List Event :=
  [⟨p.entry+220,4,[(.read,slot p 64,8)]⟩,⟨p.entry+224,4,[]⟩]

private theorem cbz_pc (u : State) (w : Address) (value : u.readReg64 (.gpr 0#5) = w) :
    scalar u 56 = if w = 0 then u.setPC (u.pc+84) else u.advancePC := by
  change (program 0).evalInst (.cbz .W64 false (.gpr 0) 84) u = _
  simp [Program.evalInst,execInstWithSvc,State.readReg,value]

theorem select_run (e : Loaded l a) (h : Found a s)
    {mask : Address} (held : reg s 22 = mask) :
    ∃ t, Steps (buffers a).entry (selectTrace (buffers a)) s t ∧ Selected a t ∧ reg t 22 = mask ∧
      AtSite a t (if answer a = 0 then 308 else 228) := by
  let p := buffers a
  let u := scalar s 55
  let t := scalar u 56
  have loc : s.pc = p.entry + 220 := h.pc
  have aligned : s.sp.toNat % 16 = 0 := by
    have al := e.geometry.frame_align (initial_align e)
    rw [frame_base] at al
    rw [h.sp]
    exact al
  have grant : Grant s 55 := by
    refine ⟨spAligned_of_mod s aligned,?_⟩
    rw [h.sp]
    exact h.stack.readable _ _ (e.readable _ _ (Or.inr (Or.inr
      (e.geometry.stack_read (stack_room e.geometry 64 8 (by decide) (by decide))))))
  have pc : u.pc = p.entry + 224 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have step := scalarStep (s := s) ⟨55,by decide⟩ (h.image e) h.running loc grant
    (scalarStep (s := u) ⟨56,by decide⟩ (h.image e) h.running pc trivial (.stop t))
  have value : u.readReg64 (.gpr 0#5) = answer a := by
    change s.mem.read64 (s.sp + 64) = _
    rw [h.sp];exact h.result
  have branch : t = if answer a = 0 then u.setPC (u.pc+84) else u.advancePC := by
    exact cbz_pc u (answer a) value
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 0 (s.mem.read64 (s.sp+64))).read j = _
    simp [RegFile.read,RegFile.write,n0]
  refine ⟨t,by simpa only [selectTrace,observe,h.sp] using step,?_⟩
  rw [branch]
  split <;> rename_i eq
  all_goals
    refine ⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,value,h.result⟩,held,?_⟩
    simp only [AtSite,State.advancePC,State.setPC,eq,if_true,if_false,pc,BitVec.add_assoc]
    rfl

end Quic.RefLost.ARM64

import Proofs.QuicRefLostARM64Crypto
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




def resolveTrace (p : Buffers) : List Event :=
  [⟨p.entry+72,4,[(.read,slot p 64,8)]⟩,⟨p.entry+76,4,[]⟩]

theorem resolve_run (e : Loaded l a) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry (resolveTrace (buffers a)) s t ∧ Crypto a t ∧ AtSite a t 80 := by
  let p := buffers a
  let u := scalar s 18
  let t := scalar u 19
  have loc : s.pc = p.entry + 72 := h.pc
  have aligned : s.sp.toNat % 16 = 0 := by
    have al := e.geometry.frame_align (initial_align e)
    rw [frame_base] at al
    rw [h.sp]
    exact al
  have grant : Grant s 18 := by
    refine ⟨spAligned_of_mod s aligned,?_⟩
    rw [h.sp]
    exact h.stack.readable _ _ (e.readable _ _ (Or.inr (Or.inr
      (e.geometry.stack_read (stack_room e.geometry 64 8 (by decide) (by decide))))))
  have pc : u.pc = p.entry + 76 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have step := scalarStep (s := s) ⟨18,by decide⟩ (h.image e) h.running loc grant
    (scalarStep (s := u) ⟨19,by decide⟩ (h.image e) h.running pc trivial (.stop t))
  have value : u.readReg64 (.gpr 0#5) = spaceWord a := by
    change s.mem.read64 (s.sp + 64) = _
    rw [h.sp];exact h.result
  refine ⟨t,by simpa only [resolveTrace,observe,h.sp] using step,
    ⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.refPtr,h.stack,?_⟩,?_⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro hj;subst j;contradiction
    rw [← h.fixed.2 _ hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 0 (s.mem.read64 (s.sp+64))).write 0 (reg u 21 + reg u 0)).read j = _
    simp [RegFile.read,RegFile.write,n0]
  · change reg s 21 + u.readReg64 (.gpr 0#5) = _
    rw [h.connPtr,value];rfl
  · change u.pc + 4 = p.entry + 80
    rw [pc,BitVec.add_assoc];rfl

end Quic.RefLost.ARM64

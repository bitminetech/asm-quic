import Proofs.QuicRefLostARM64Control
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

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

structure Returned (a : Invocation os) (s : State) : Prop where
  pc : s.pc = (buffers a).ret
  zero : reg s 0 = 0
  sp : s.sp = a.initial.sp
  live : s.status = .Running
  vec : s.vregs = a.initial.vregs
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → s.regs.read j = a.initial.regs.read j
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

def returnTrace (p : Buffers) : List Event :=
  [⟨p.entry + 308,4,[]⟩,
   ⟨p.entry + 312,4,[(.read,slot p 48,16)]⟩,
   ⟨p.entry + 316,4,[(.read,slot p 32,16)]⟩,
   ⟨p.entry + 320,4,[(.read,slot p 16,16)]⟩,
   ⟨p.entry + 324,4,[(.read,slot p 0,16)]⟩,
   ⟨p.entry + 328,4,[]⟩]

theorem return_run (e : Loaded l a) (h : Control a s) (pc : s.pc = (buffers a).entry + 308) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s77 := scalar s 77
  let s78 := scalar s77 78
  let s79 := scalar s78 79
  let s80 := scalar s79 80
  let s81 := scalar s80 81
  let s82 := scalar s81 82
  have image := h.image e
  have align : s.spAligned = true := by
    have a := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
    rw [frame_base] at a
    exact spAligned_of_mod s (h.sp.symm ▸ a)
  have reads (i : Nat) (fit : i + 8 ≤ 96) : s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true := by
    rw [h.sp]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inr
      (e.geometry.stack_read (stack_room e.geometry i 8 fit (by decide))))))
  have g78 : Grant s77 78 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧
      s.mem.canRead (s.sp + 48 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 48 (by decide),reads 56 (by decide)⟩
  have g79 : Grant s78 79 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧
      s.mem.canRead (s.sp + 32 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 32 (by decide),reads 40 (by decide)⟩
  have g80 : Grant s79 80 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧
      s.mem.canRead (s.sp + 16 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 16 (by decide),reads 24 (by decide)⟩
  have g81 : Grant s80 81 := by
    change s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
      s.mem.canRead (s.sp + 8) 8 = true
    exact ⟨align, by simpa using reads 0 (by decide), reads 8 (by decide)⟩
  have pc77 : s77.pc = p.entry + 312 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have pc78 : s78.pc = p.entry + 316 := by
    change s77.pc + 4 = _
    rw [pc77,BitVec.add_assoc]; rfl
  have pc79 : s79.pc = p.entry + 320 := by
    change s78.pc + 4 = _
    rw [pc78,BitVec.add_assoc]; rfl
  have pc80 : s80.pc = p.entry + 324 := by
    change s79.pc + 4 = _
    rw [pc79,BitVec.add_assoc]; rfl
  have pc81 : s81.pc = p.entry + 328 := by
    change s80.pc + 4 = _
    rw [pc80,BitVec.add_assoc]; rfl
  have path : Steps p.entry (returnTrace p) s s82 := by
    have run :=
      scalarStep (s := s) ⟨77,by decide⟩ image h.running pc trivial
        (scalarStep (s := s77) ⟨78,by decide⟩ image h.running pc77 g78
          (scalarStep (s := s78) ⟨79,by decide⟩ image h.running pc78 g79
            (scalarStep (s := s79) ⟨80,by decide⟩ image h.running pc79 g80
              (scalarStep (s := s80) ⟨81,by decide⟩ image h.running pc80 g81
                (scalarStep (s := s81) ⟨82,by decide⟩ image h.running pc81 trivial (.stop s82))))))
    have sp77 : s77.sp = frame p := h.sp
    have sp78 : s78.sp = frame p := h.sp
    have sp79 : s79.sp = frame p := h.sp
    have sp80 : s80.sp = frame p := h.sp
    simpa only [returnTrace,observe,sp77,sp78,sp79,sp80,slot,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using run
  have r23 : s.mem.read64 (s.sp + 48) = reg a.initial 23 := by
    rw [h.sp]
    exact h.saved.saved23
  have r24 : s.mem.read64 (s.sp + 48 + 8) = reg a.initial 24 := by
    rw [h.sp,BitVec.add_assoc]
    exact h.saved.saved24
  have r21 : s.mem.read64 (s.sp + 32) = reg a.initial 21 := by
    rw [h.sp]
    exact h.saved.saved21
  have r22 : s.mem.read64 (s.sp + 32 + 8) = reg a.initial 22 := by
    rw [h.sp,BitVec.add_assoc]
    exact h.saved.saved22
  have r19 : s.mem.read64 (s.sp + 16) = reg a.initial 19 := by
    rw [h.sp]
    exact h.saved.saved19
  have r20 : s.mem.read64 (s.sp + 16 + 8) = reg a.initial 20 := by
    rw [h.sp,BitVec.add_assoc]
    exact h.saved.saved20
  have r29 : s.mem.read64 s.sp = reg a.initial 29 := by
    rw [h.sp]
    simpa [slot] using h.saved.saved29
  have r30 : s.mem.read64 (s.sp + 8) = reg a.initial 30 := by
    rw [h.sp]
    exact h.saved.saved30
  refine ⟨s82,path,⟨r30,rfl,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
  · change s.sp + 96 = p.sp
    rw [h.sp]; unfold frame p; bv_omega
  · intro j hi
    have no0 : j ≠ 0#5 := by intro eq; subst j; contradiction
    change (((((((((s.regs.write 0 0).write 23 (s.mem.read64 (s.sp + 48))).write 24 (s.mem.read64 (s.sp + 48 + 8))).write 21 (s.mem.read64 (s.sp + 32))).write 22 (s.mem.read64 (s.sp + 32 + 8))).write 19 (s.mem.read64 (s.sp + 16))).write 20 (s.mem.read64 (s.sp + 16 + 8))).write 29 (s.mem.read64 s.sp)).write 30 (s.mem.read64 (s.sp + 8))).read j = _
    rw [r23,r24,r21,r22,r19,r20,r29,r30]
    by_cases n23 : j = 23#5
    · subst j; rfl
    by_cases n24 : j = 24#5
    · subst j; rfl
    by_cases n21 : j = 21#5
    · subst j; rfl
    by_cases n22 : j = 22#5
    · subst j; rfl
    by_cases n19 : j = 19#5
    · subst j; rfl
    by_cases n20 : j = 20#5
    · subst j; rfl
    by_cases n29 : j = 29#5
    · subst j; rfl
    by_cases n30 : j = 30#5
    · subst j; rfl
    have same := h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30
    simp [RegFile.read,RegFile.write,no0,n19,n20,n21,n22,n23,n24,n29,n30] at same ⊢
    exact same

end Quic.RefLost.ARM64

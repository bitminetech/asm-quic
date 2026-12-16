import Proofs.QuicConfirmARM64Control
import Proofs.QuicConfirmGeometry

namespace Quic.Confirm.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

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
  result : reg s 0 = 0
  sp : s.sp = a.initial.sp
  live : s.status = .Running
  vec : s.vregs = a.initial.vregs
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → s.regs.read j = a.initial.regs.read j
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

def returnTrace (p : Buffers) : List Event :=
  [⟨p.entry + 100,4,[(.read,slot p 80,16)]⟩,
   ⟨p.entry + 104,4,[(.read,slot p 64,16)]⟩,
   ⟨p.entry + 108,4,[(.read,slot p 48,16)]⟩,
   ⟨p.entry + 112,4,[(.read,slot p 32,16)]⟩,
   ⟨p.entry + 116,4,[(.read,slot p 16,16)]⟩,
   ⟨p.entry + 120,4,[(.read,slot p 0,16)]⟩,
   ⟨p.entry + 124,4,[]⟩]

theorem return_run (e : Loaded l a) (h : Control a s) (pc : s.pc = (buffers a).entry + 100)
    (value : reg s 0 = 0) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s1 := scalar s 25
  let s2 := scalar s1 26
  let s3 := scalar s2 27
  let s4 := scalar s3 28
  let s5 := scalar s4 29
  let s6 := scalar s5 30
  let s7 := scalar s6 31
  have image := h.image e
  have align : s.spAligned = true := by
    have a := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
    rw [frame_base] at a
    exact spAligned_of_mod s (h.sp.symm ▸ a)
  have reads (i : Nat) (fit : i + 8 ≤ 112) : s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true := by
    rw [h.sp]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inr
      (e.geometry.stack_read (stack_room e.geometry i 8 fit (by decide))))))
  have g1 : Grant s 25 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 80) 8 = true ∧
      s.mem.canRead (s.sp + 80 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 80 (by decide),reads 88 (by decide)⟩
  have g2 : Grant s1 26 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true ∧
      s.mem.canRead (s.sp + 64 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 64 (by decide),reads 72 (by decide)⟩
  have g3 : Grant s2 27 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧
      s.mem.canRead (s.sp + 48 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 48 (by decide),reads 56 (by decide)⟩
  have g4 : Grant s3 28 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧
      s.mem.canRead (s.sp + 32 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 32 (by decide),reads 40 (by decide)⟩
  have g5 : Grant s4 29 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧
      s.mem.canRead (s.sp + 16 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 16 (by decide),reads 24 (by decide)⟩
  have g6 : Grant s5 30 := by
    change s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
      s.mem.canRead (s.sp + 8) 8 = true
    exact ⟨align, by simpa using reads 0 (by decide), reads 8 (by decide)⟩
  have pc1 : s1.pc = p.entry + 104 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have pc2 : s2.pc = p.entry + 108 := by
    change s1.pc + 4 = _
    rw [pc1,BitVec.add_assoc]; rfl
  have pc3 : s3.pc = p.entry + 112 := by
    change s2.pc + 4 = _
    rw [pc2,BitVec.add_assoc]; rfl
  have pc4 : s4.pc = p.entry + 116 := by
    change s3.pc + 4 = _
    rw [pc3,BitVec.add_assoc]; rfl
  have pc5 : s5.pc = p.entry + 120 := by
    change s4.pc + 4 = _
    rw [pc4,BitVec.add_assoc]; rfl
  have pc6 : s6.pc = p.entry + 124 := by
    change s5.pc + 4 = _
    rw [pc5,BitVec.add_assoc]; rfl
  have path : Steps p.entry (returnTrace p) s s7 := by
    have run :=
      scalarStep (s := s) ⟨25,by decide⟩ image h.running pc g1
        (scalarStep (s := s1) ⟨26,by decide⟩ image h.running pc1 g2
        (scalarStep (s := s2) ⟨27,by decide⟩ image h.running pc2 g3
          (scalarStep (s := s3) ⟨28,by decide⟩ image h.running pc3 g4
            (scalarStep (s := s4) ⟨29,by decide⟩ image h.running pc4 g5
              (scalarStep (s := s5) ⟨30,by decide⟩ image h.running pc5 g6
                (scalarStep (s := s6) ⟨31,by decide⟩ image h.running pc6 trivial (.stop s7)))))))
    have sp0 : s.sp = frame p := h.sp
    have sp1 : s1.sp = frame p := h.sp
    have sp2 : s2.sp = frame p := h.sp
    have sp3 : s3.sp = frame p := h.sp
    have sp4 : s4.sp = frame p := h.sp
    have sp5 : s5.sp = frame p := h.sp
    simpa only [returnTrace,observe,sp0,sp1,sp2,sp3,sp4,sp5,slot,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using run
  have r27 : s.mem.read64 (s.sp + 80) = reg a.initial 27 := by
    rw [h.sp]
    exact h.saved.saved27
  have r28 : s.mem.read64 (s.sp + 80 + 8) = reg a.initial 28 := by
    rw [h.sp,BitVec.add_assoc]
    exact h.saved.saved28
  have r25 : s.mem.read64 (s.sp + 64) = reg a.initial 25 := by
    rw [h.sp]
    exact h.saved.saved25
  have r26 : s.mem.read64 (s.sp + 64 + 8) = reg a.initial 26 := by
    rw [h.sp,BitVec.add_assoc]
    exact h.saved.saved26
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
  refine ⟨s7,path,⟨r30,value,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
  · change s.sp + 112 = p.sp
    rw [h.sp]; unfold frame p; bv_omega
  · intro j hi
    have no0 : j ≠ 0#5 := by intro eq; subst j; contradiction
    change ((((((((((((s.regs.write 27 (s.mem.read64 (s.sp + 80))).write 28 (s.mem.read64 (s.sp + 80 + 8))).write 25 (s.mem.read64 (s.sp + 64))).write 26 (s.mem.read64 (s.sp + 64 + 8))).write 23 (s.mem.read64 (s.sp + 48))).write 24 (s.mem.read64 (s.sp + 48 + 8))).write 21 (s.mem.read64 (s.sp + 32))).write 22 (s.mem.read64 (s.sp + 32 + 8))).write 19 (s.mem.read64 (s.sp + 16))).write 20 (s.mem.read64 (s.sp + 16 + 8))).write 29 (s.mem.read64 s.sp)).write 30 (s.mem.read64 (s.sp + 8))).read j = _
    rw [r27,r28,r25,r26,r23,r24,r21,r22,r19,r20,r29,r30]
    by_cases n27 : j = 27#5
    · subst j; rfl
    by_cases n28 : j = 28#5
    · subst j; rfl
    by_cases n25 : j = 25#5
    · subst j; rfl
    by_cases n26 : j = 26#5
    · subst j; rfl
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
    have same := h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    simp [RegFile.read,RegFile.write,no0,n19,n20,n21,n22,n23,n24,n25,n26,n27,n28,n29,n30] at same ⊢
    exact same

end Quic.Confirm.Machine.ARM64

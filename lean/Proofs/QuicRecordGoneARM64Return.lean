import Proofs.QuicRecordGoneARM64Control
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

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
  [⟨p.entry + 208,4,[]⟩,
   ⟨p.entry + 212,4,[(.read,slot p 80,16)]⟩,
   ⟨p.entry + 216,4,[(.read,slot p 64,16)]⟩,
   ⟨p.entry + 220,4,[(.read,slot p 48,16)]⟩,
   ⟨p.entry + 224,4,[(.read,slot p 32,16)]⟩,
   ⟨p.entry + 228,4,[(.read,slot p 16,16)]⟩,
   ⟨p.entry + 232,4,[(.read,slot p 0,16)]⟩,
   ⟨p.entry + 236,4,[]⟩]

theorem return_run (e : Loaded l a) (h : Control a s) (pc : s.pc = (buffers a).entry + 208) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s52 := scalar s 52
  let s53 := scalar s52 53
  let s54 := scalar s53 54
  let s55 := scalar s54 55
  let s56 := scalar s55 56
  let s57 := scalar s56 57
  let s58 := scalar s57 58
  let s59 := scalar s58 59
  have image := h.image e
  have align : s.spAligned = true := by
    have a := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
    rw [frame_base] at a
    exact spAligned_of_mod s (h.sp.symm ▸ a)
  have reads (i : Nat) (fit : i + 8 ≤ 128) : s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true := by
    rw [h.sp]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inr
      (e.geometry.stack_read (stack_room e.geometry i 8 fit (by decide))))))
  have g53 : Grant s52 53 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 80) 8 = true ∧
      s.mem.canRead (s.sp + 80 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 80 (by decide),reads 88 (by decide)⟩
  have g54 : Grant s53 54 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true ∧
      s.mem.canRead (s.sp + 64 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 64 (by decide),reads 72 (by decide)⟩
  have g55 : Grant s54 55 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧
      s.mem.canRead (s.sp + 48 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 48 (by decide),reads 56 (by decide)⟩
  have g56 : Grant s55 56 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧
      s.mem.canRead (s.sp + 32 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 32 (by decide),reads 40 (by decide)⟩
  have g57 : Grant s56 57 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧
      s.mem.canRead (s.sp + 16 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 16 (by decide),reads 24 (by decide)⟩
  have g58 : Grant s57 58 := by
    change s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
      s.mem.canRead (s.sp + 8) 8 = true
    exact ⟨align, by simpa using reads 0 (by decide), reads 8 (by decide)⟩
  have pc52 : s52.pc = p.entry + 212 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have pc53 : s53.pc = p.entry + 216 := by
    change s52.pc + 4 = _
    rw [pc52,BitVec.add_assoc]; rfl
  have pc54 : s54.pc = p.entry + 220 := by
    change s53.pc + 4 = _
    rw [pc53,BitVec.add_assoc]; rfl
  have pc55 : s55.pc = p.entry + 224 := by
    change s54.pc + 4 = _
    rw [pc54,BitVec.add_assoc]; rfl
  have pc56 : s56.pc = p.entry + 228 := by
    change s55.pc + 4 = _
    rw [pc55,BitVec.add_assoc]; rfl
  have pc57 : s57.pc = p.entry + 232 := by
    change s56.pc + 4 = _
    rw [pc56,BitVec.add_assoc]; rfl
  have pc58 : s58.pc = p.entry + 236 := by
    change s57.pc + 4 = _
    rw [pc57,BitVec.add_assoc]; rfl
  have path : Steps p.entry (returnTrace p) s s59 := by
    have run :=
      scalarStep (s := s) ⟨52,by decide⟩ image h.running pc trivial
        (scalarStep (s := s52) ⟨53,by decide⟩ image h.running pc52 g53
        (scalarStep (s := s53) ⟨54,by decide⟩ image h.running pc53 g54
        (scalarStep (s := s54) ⟨55,by decide⟩ image h.running pc54 g55
          (scalarStep (s := s55) ⟨56,by decide⟩ image h.running pc55 g56
            (scalarStep (s := s56) ⟨57,by decide⟩ image h.running pc56 g57
              (scalarStep (s := s57) ⟨58,by decide⟩ image h.running pc57 g58
                (scalarStep (s := s58) ⟨59,by decide⟩ image h.running pc58 trivial (.stop s59))))))))
    have sp52 : s52.sp = frame p := h.sp
    have sp53 : s53.sp = frame p := h.sp
    have sp54 : s54.sp = frame p := h.sp
    have sp55 : s55.sp = frame p := h.sp
    have sp56 : s56.sp = frame p := h.sp
    have sp57 : s57.sp = frame p := h.sp
    simpa only [returnTrace,observe,sp52,sp53,sp54,sp55,sp56,sp57,slot,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using run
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
  refine ⟨s59,path,⟨r30,rfl,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
  · change s.sp + 128 = p.sp
    rw [h.sp]; unfold frame p; bv_omega
  · intro j hi
    have no0 : j ≠ 0#5 := by intro eq; subst j; contradiction
    change (((((((((((((s.regs.write 0 0).write 27 (s.mem.read64 (s.sp + 80))).write 28 (s.mem.read64 (s.sp + 80 + 8))).write 25 (s.mem.read64 (s.sp + 64))).write 26 (s.mem.read64 (s.sp + 64 + 8))).write 23 (s.mem.read64 (s.sp + 48))).write 24 (s.mem.read64 (s.sp + 48 + 8))).write 21 (s.mem.read64 (s.sp + 32))).write 22 (s.mem.read64 (s.sp + 32 + 8))).write 19 (s.mem.read64 (s.sp + 16))).write 20 (s.mem.read64 (s.sp + 16 + 8))).write 29 (s.mem.read64 s.sp)).write 30 (s.mem.read64 (s.sp + 8))).read j = _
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

end Quic.RecordGone.ARM64

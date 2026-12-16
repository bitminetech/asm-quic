import Proofs.QuicDetectLossARM64Control
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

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
  result : reg s 0 = status a.input.x
  sp : s.sp = a.initial.sp
  live : s.status = .Running
  vec : s.vregs = a.initial.vregs
  regs : ∀ j : BitVec 5, 18 ≤ j.toNat → s.regs.read j = a.initial.regs.read j
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

def returnTrace (p : Buffers) : List Event :=
  [⟨p.entry + 596,4,[(.read,slot p 80,16)]⟩,
   ⟨p.entry + 600,4,[(.read,slot p 64,16)]⟩,
   ⟨p.entry + 604,4,[(.read,slot p 48,16)]⟩,
   ⟨p.entry + 608,4,[(.read,slot p 32,16)]⟩,
   ⟨p.entry + 612,4,[(.read,slot p 16,16)]⟩,
   ⟨p.entry + 616,4,[(.read,slot p 0,16)]⟩,
   ⟨p.entry + 620,4,[]⟩]

theorem return_run (e : Loaded l a) (h : Control a s) (pc : s.pc = (buffers a).entry + 596)
    (value : reg s 0 = status a.input.x) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s149 := scalar s 149
  let s150 := scalar s149 150
  let s151 := scalar s150 151
  let s152 := scalar s151 152
  let s153 := scalar s152 153
  let s154 := scalar s153 154
  let s155 := scalar s154 155
  have image := h.image e
  have align : s.spAligned = true := by
    have a := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
    rw [frame_base] at a
    exact spAligned_of_mod s (h.sp.symm ▸ a)
  have reads (i : Nat) (fit : i + 8 ≤ 176) : s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true := by
    rw [h.sp]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inr
      (e.geometry.stack_read (stack_room e.geometry i 8 fit (by decide))))))
  have g149 : Grant s 149 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 80) 8 = true ∧
      s.mem.canRead (s.sp + 80 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 80 (by decide),reads 88 (by decide)⟩
  have g150 : Grant s149 150 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true ∧
      s.mem.canRead (s.sp + 64 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 64 (by decide),reads 72 (by decide)⟩
  have g151 : Grant s150 151 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧
      s.mem.canRead (s.sp + 48 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 48 (by decide),reads 56 (by decide)⟩
  have g152 : Grant s151 152 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧
      s.mem.canRead (s.sp + 32 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 32 (by decide),reads 40 (by decide)⟩
  have g153 : Grant s152 153 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧
      s.mem.canRead (s.sp + 16 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 16 (by decide),reads 24 (by decide)⟩
  have g154 : Grant s153 154 := by
    change s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
      s.mem.canRead (s.sp + 8) 8 = true
    exact ⟨align, by simpa using reads 0 (by decide), reads 8 (by decide)⟩
  have pc149 : s149.pc = p.entry + 600 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have pc150 : s150.pc = p.entry + 604 := by
    change s149.pc + 4 = _
    rw [pc149,BitVec.add_assoc]; rfl
  have pc151 : s151.pc = p.entry + 608 := by
    change s150.pc + 4 = _
    rw [pc150,BitVec.add_assoc]; rfl
  have pc152 : s152.pc = p.entry + 612 := by
    change s151.pc + 4 = _
    rw [pc151,BitVec.add_assoc]; rfl
  have pc153 : s153.pc = p.entry + 616 := by
    change s152.pc + 4 = _
    rw [pc152,BitVec.add_assoc]; rfl
  have pc154 : s154.pc = p.entry + 620 := by
    change s153.pc + 4 = _
    rw [pc153,BitVec.add_assoc]; rfl
  have path : Steps p.entry (returnTrace p) s s155 := by
    have run :=
      scalarStep (s := s) ⟨149,by decide⟩ image h.running pc g149
        (scalarStep (s := s149) ⟨150,by decide⟩ image h.running pc149 g150
        (scalarStep (s := s150) ⟨151,by decide⟩ image h.running pc150 g151
          (scalarStep (s := s151) ⟨152,by decide⟩ image h.running pc151 g152
            (scalarStep (s := s152) ⟨153,by decide⟩ image h.running pc152 g153
              (scalarStep (s := s153) ⟨154,by decide⟩ image h.running pc153 g154
                (scalarStep (s := s154) ⟨155,by decide⟩ image h.running pc154 trivial (.stop s155)))))))
    have sp52 : s.sp = frame p := h.sp
    have sp149 : s149.sp = frame p := h.sp
    have sp150 : s150.sp = frame p := h.sp
    have sp151 : s151.sp = frame p := h.sp
    have sp152 : s152.sp = frame p := h.sp
    have sp153 : s153.sp = frame p := h.sp
    simpa only [returnTrace,observe,sp52,sp149,sp150,sp151,sp152,sp153,slot,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using run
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
  refine ⟨s155,path,⟨r30,value,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
  · change s.sp + 176 = p.sp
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

end Quic.DetectLoss.Machine.ARM64

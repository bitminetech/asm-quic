import Proofs.QuicStreamAckedARM64Test
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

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
  [⟨p.entry + 228,4,[]⟩,
   ⟨p.entry + 232,4,[(.read,slot p 48,16)]⟩,
   ⟨p.entry + 236,4,[(.read,slot p 32,16)]⟩,
   ⟨p.entry + 240,4,[(.read,slot p 16,16)]⟩,
   ⟨p.entry + 244,4,[(.read,slot p 0,16)]⟩,
   ⟨p.entry + 248,4,[]⟩]

theorem return_run (e : Loaded l a) (h : Control a s) (pc : s.pc = (buffers a).entry + 228) :
    ∃ t, Steps (buffers a).entry (returnTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let s57 := scalar s 57
  let s58 := scalar s57 58
  let s59 := scalar s58 59
  let s60 := scalar s59 60
  let s61 := scalar s60 61
  let s62 := scalar s61 62
  have image := h.image e
  have align : s.spAligned = true := by
    have a := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
    rw [frame_base] at a
    exact spAligned_of_mod s (h.sp.symm ▸ a)
  have reads (i : Nat) (fit : i + 8 ≤ 96) : s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true := by
    rw [h.sp]
    exact h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inr
      (e.geometry.stack_read (stack_room e.geometry i 8 fit (by decide))))))
  have g58 : Grant s57 58 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧
      s.mem.canRead (s.sp + 48 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 48 (by decide),reads 56 (by decide)⟩
  have g59 : Grant s58 59 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧
      s.mem.canRead (s.sp + 32 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 32 (by decide),reads 40 (by decide)⟩
  have g60 : Grant s59 60 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧
      s.mem.canRead (s.sp + 16 + 8) 8 = true
    rw [BitVec.add_assoc]
    exact ⟨align,reads 16 (by decide),reads 24 (by decide)⟩
  have g61 : Grant s60 61 := by
    change s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧
      s.mem.canRead (s.sp + 8) 8 = true
    exact ⟨align, by simpa using reads 0 (by decide), reads 8 (by decide)⟩
  have pc57 : s57.pc = p.entry + 232 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have pc58 : s58.pc = p.entry + 236 := by
    change s57.pc + 4 = _
    rw [pc57,BitVec.add_assoc]; rfl
  have pc59 : s59.pc = p.entry + 240 := by
    change s58.pc + 4 = _
    rw [pc58,BitVec.add_assoc]; rfl
  have pc60 : s60.pc = p.entry + 244 := by
    change s59.pc + 4 = _
    rw [pc59,BitVec.add_assoc]; rfl
  have pc61 : s61.pc = p.entry + 248 := by
    change s60.pc + 4 = _
    rw [pc60,BitVec.add_assoc]; rfl
  have path : Steps p.entry (returnTrace p) s s62 := by
    have run :=
      scalarStep (s := s) ⟨57,by decide⟩ image h.running pc trivial
        (scalarStep (s := s57) ⟨58,by decide⟩ image h.running pc57 g58
          (scalarStep (s := s58) ⟨59,by decide⟩ image h.running pc58 g59
            (scalarStep (s := s59) ⟨60,by decide⟩ image h.running pc59 g60
              (scalarStep (s := s60) ⟨61,by decide⟩ image h.running pc60 g61
                (scalarStep (s := s61) ⟨62,by decide⟩ image h.running pc61 trivial (.stop s62))))))
    have sp57 : s57.sp = frame p := h.sp
    have sp58 : s58.sp = frame p := h.sp
    have sp59 : s59.sp = frame p := h.sp
    have sp60 : s60.sp = frame p := h.sp
    simpa only [returnTrace,observe,sp57,sp58,sp59,sp60,slot,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using run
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
  refine ⟨s62,path,⟨r30,rfl,?_,h.running,h.fixed.1,?_,h.writes⟩,rfl⟩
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

end Quic.StreamAcked.ARM64

import Proofs.QuicStreamAckedARM64Read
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


def fieldTrace (p : Buffers) : List Event :=
  [⟨p.entry + 20,4,[]⟩, ⟨p.entry + 24,4,[(.read,p.request,16)]⟩,
   ⟨p.entry + 28,4,[(.read,p.request+16,16)]⟩, ⟨p.entry + 32,4,[]⟩,
   ⟨p.entry + 36,4,[]⟩, ⟨p.entry + 40,4,[(.write,slot p 88,8)]⟩]

theorem field_run (e : Loaded l a) (h : Boot a s) :
    ∃ t, Steps (buffers a).entry (fieldTrace (buffers a)) s t ∧ Fields a t := by
  let p := buffers a
  let s5 := scalar s 5
  let s6 := scalar s5 6
  let s7 := scalar s6 7
  let s8 := scalar s7 8
  let s9 := scalar s8 9
  let s10 := scalar s9 10
  have fetch := stack_image e h.writes
  have reads := request_words e h.writes
  have r (d : Nat) (fit : d + 8 ≤ 32) : s.mem.canRead (p.request + BitVec.ofNat 64 d) 8 = true :=
    h.writes.readable _ _ (e.readable _ _ (Or.inr (Or.inl (inside_offset e.geometry.inputValid fit (by decide)))))
  have g6 : Grant s5 6 := by
    change s.mem.canRead (reg s 1) 8 = true ∧ s.mem.canRead (reg s 1 + 8) 8 = true
    rw [h.arg]
    exact ⟨by simpa using r 0 (by decide), r 8 (by decide)⟩
  have g7 : Grant s6 7 := by
    change s.mem.canRead (reg s 1 + 16) 8 = true ∧ s.mem.canRead (reg s 1 + 16 + 8) 8 = true
    rw [h.arg,BitVec.add_assoc]
    exact ⟨r 16 (by decide),r 24 (by decide)⟩
  have g10 : Grant s9 10 := by
    have align := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
    rw [frame_base] at align
    change s.spAligned = true ∧ s.mem.canWrite (s.sp + 88) 8 = true
    rw [h.writes.writeable,h.sp]
    exact ⟨spAligned_of_mod _ (h.sp.symm ▸ align),
      e.writable _ _ (Or.inr (stack_room e.geometry 88 8 (by decide) (by decide)))⟩
  have pc5 : s5.pc = p.entry + 24 := by
    change s.pc + 4 = _
    rw [h.pc]
    unfold p; bv_omega
  have pc6 : s6.pc = p.entry + 28 := by
    change s5.pc + 4 = _
    rw [pc5]
    bv_omega
  have pc7 : s7.pc = p.entry + 32 := by
    change s6.pc + 4 = _
    rw [pc6]
    bv_omega
  have pc8 : s8.pc = p.entry + 36 := by
    change s7.pc + 4 = _
    rw [pc7]
    bv_omega
  have pc9 : s9.pc = p.entry + 40 := by
    change s8.pc + 4 = _
    rw [pc8]
    bv_omega
  have pc10 : s10.pc = p.entry + 44 := by
    change s9.pc + 4 = _
    rw [pc9]
    bv_omega
  have path : Steps p.entry (fieldTrace p) s s10 := by
    have run := scalarStep (s := s) ⟨5,by decide⟩ fetch h.running h.pc trivial
      (scalarStep (s := s5) ⟨6,by decide⟩ fetch h.running pc5 g6
        (scalarStep (s := s6) ⟨7,by decide⟩ fetch h.running pc6 g7
          (scalarStep (s := s7) ⟨8,by decide⟩ fetch h.running pc7 trivial
            (scalarStep (s := s8) ⟨9,by decide⟩ fetch h.running pc8 trivial
              (scalarStep (s := s9) ⟨10,by decide⟩ fetch h.running pc9 g10 (.stop s10))))))
    have a5 : reg s5 1 = p.request := h.arg
    have a6 : reg s6 1 = p.request := h.arg
    have sp : s9.sp = frame p := h.sp
    simpa only [observe,a5,a6,sp,fieldTrace] using run
  have keyRead : s.mem.read64 (reg s 1) = key a := by rw [h.arg]; exact reads.r0
  have finalMem : s10.mem = s.mem.write64 (slot p 88) (key a) := by
    change s.mem.write64 (s.sp + 88) (s.mem.read64 (reg s 1)) = _
    rw [h.sp,keyRead]
    rfl
  refine ⟨s10,path,pc10,h.running,h.sp,h.state,?_,?_,?_,?_,?_,?_,?_⟩
  · change reg s 0 + s.mem.read64 (reg s 1) = _
    rw [h.state,keyRead]; rfl
  · change s.mem.read64 (reg s 1 + 8) = _
    rw [h.arg]; exact reads.r8
  · change s.mem.read64 (reg s 1 + 8) + s.mem.read64 (reg s 1 + 16) = _
    rw [h.arg,reads.r8,reads.r16]; rfl
  · change s.mem.read64 (reg s 1 + 16 + 8) = _
    rw [h.arg,BitVec.add_assoc]; exact reads.r24
  · refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n29 n30
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    have n3 : j ≠ 3#5 := by intro hj; subst j; contradiction
    have keep := h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30
    rw [← keep]
    change (((((((s.regs.write 19 (reg s 0)).write 9 (s.mem.read64 (reg s 1))).write 21
      (s.mem.read64 (reg s 1 + 8))).write 22 (s.mem.read64 (reg s 1 + 16))).write 3
      (s.mem.read64 (reg s 1 + 16 + 8))).write 20 (reg s 0 + s.mem.read64 (reg s 1))).write 22
      (reg s7 21 + reg s7 22)).read j = _
    simp [RegFile.read,RegFile.write,n3,n9,n19,n20,n21,n22]
  · rw [finalMem]
    exact save_offset e.geometry h.spills _
  · rw [finalMem]
    exact h.writes.trans (stack_word e.geometry 88 (by decide) _ _)

end Quic.StreamAcked.ARM64

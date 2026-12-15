import Proofs.QuicStreamAckedARM64Pack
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

structure AddArgs (a : Invocation os) (s : State) (i : Nat) (r : Interval) : Prop
    extends Working a s r where
  pc : Located a s i
  listArg : reg s 0 = streamPtr a + 200
  reqArg : reg s 1 = frame (buffers a) + 64
  packet : Packed (buffers a) s.mem (input a).incoming 6

def argsTrace (p : Buffers) : List Event :=
  [⟨p.entry + 80,4,[]⟩,⟨p.entry + 84,4,[(.write,frame p + 64,16)]⟩,
   ⟨p.entry + 88,4,[]⟩,⟨p.entry + 92,4,[(.write,frame p + 80,8)]⟩,⟨p.entry + 96,4,[]⟩]

theorem args_run (e : Loaded l a) (h : Marked a s) :
    ∃ t, Steps (buffers a).entry (argsTrace (buffers a)) s t ∧
      AddArgs a t 100 (input a).incoming ∧
      View (buffers a) (arena a t) (mark (arena a a.initial) (input a)) := by
  let p := buffers a
  obtain ⟨packet,saved,writes⟩ := pack_spec e.geometry h.saved (input a).incoming 6
  let s20 := scalar s 20
  let s21 := scalar s20 21
  let s22 := scalar s21 22
  let s23 := scalar s22 23
  let s24 := scalar s23 24
  have pc : s.pc = p.entry + 80 := h.pc
  let m1 := s.mem.write64 (slot p 64) (input a).incoming.start
  let m2 := m1.write64 (slot p 72) (input a).incoming.stop
  have w2 : MemoryFrame (p.stackWrite os.profile).Contains s.mem m2 := (stack_word e.geometry 64 (by decide) s.mem (input a).incoming.start).trans
    (stack_word e.geometry 72 (by decide) m1 (input a).incoming.stop)
  have mid : s21.mem = m2 := by
    change (s.mem.write64 (s.sp + 64) (reg s 21)).write64 ((s.sp + 64)+8) (reg s 22) = _
    rw [h.sp,h.start,h.stop,BitVec.add_assoc]; rfl
  have im2 : HasImage p.entry s21.mem := by
    rw [mid]; exact image_preserved e.geometry (h.image e) w2
  have align := e.geometry.frame_align (by cases os <;> exact e.stackAligned)
  rw [frame_base] at align
  have g21 : Grant s20 21 := by
    change s.spAligned = true ∧ s.mem.canWrite (s.sp + 64) 8 = true ∧
      s.mem.canWrite ((s.sp + 64)+8) 8 = true
    rw [h.sp,BitVec.add_assoc,h.writes.writeable,h.writes.writeable]
    exact ⟨spAligned_of_mod _ (h.sp.symm ▸ align),
      e.writable _ _ (Or.inr (stack_room e.geometry 64 8 (by decide) (by decide))),
      e.writable _ _ (Or.inr (stack_room e.geometry 72 8 (by decide) (by decide)))⟩
  have g23 : Grant s22 23 := by
    change s.spAligned = true ∧ s21.mem.canWrite (s.sp + 80) 8 = true
    rw [mid,h.sp,w2.writeable,h.writes.writeable]
    exact ⟨spAligned_of_mod _ (h.sp.symm ▸ align),
      e.writable _ _ (Or.inr (stack_room e.geometry 80 8 (by decide) (by decide)))⟩
  have final : s23.mem = pack p s.mem (input a).incoming 6 := by
    change s21.mem.write64 (s.sp + 80) 6 = _
    rw [mid,h.sp]; rfl
  have im3 : HasImage p.entry s23.mem := by
    rw [final]; exact image_preserved e.geometry (h.image e) writes
  have pc20 : s20.pc = p.entry + 84 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have pc21 : s21.pc = p.entry + 88 := by
    change s20.pc + 4 = _
    rw [pc20,BitVec.add_assoc]; rfl
  have pc22 : s22.pc = p.entry + 92 := by
    change s21.pc + 4 = _
    rw [pc21,BitVec.add_assoc]; rfl
  have pc23 : s23.pc = p.entry + 96 := by
    change s22.pc + 4 = _
    rw [pc22,BitVec.add_assoc]; rfl
  have pc24 : s24.pc = p.entry + 100 := by
    change s23.pc + 4 = _
    rw [pc23,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨20,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := s20) ⟨21,by decide⟩ (h.image e) h.running pc20 g21
    (scalarStep (s := s21) ⟨22,by decide⟩ im2 h.running pc21 trivial
    (scalarStep (s := s22) ⟨23,by decide⟩ im2 h.running pc22 g23
    (scalarStep (s := s23) ⟨24,by decide⟩ im3 h.running pc23 trivial (.stop s24)))))
  have endMem : s24.mem = pack p s.mem (input a).incoming 6 := final
  refine ⟨s24,?_,⟨⟨⟨h.running,h.sp,?_,?_,?_⟩,h.state,h.ptr,h.start,h.stop⟩,pc24,?_,?_,?_⟩,?_⟩
  · have sp1 : s20.sp = frame p := h.sp
    have sp2 : s22.sp = frame p := h.sp
    simpa only [argsTrace,observe,sp1,sp2] using path
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (0#5).toNat) hi
    have n1 : j ≠ 1#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
    have n9 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (((s.regs.write 0 (reg s 20 + 200)).write 9 6).write 1 (s.sp + 64)).read j = _
    simp [RegFile.read,RegFile.write,n0,n1,n9]
  · rw [endMem]; exact saved
  · rw [endMem]; exact h.writes.trans (writes.weaken fun _ => Or.inr)
  · change reg s 20 + 200 = _
    rw [h.ptr]
  · change s.sp + 64 = _
    rw [h.sp]
  · rw [endMem]; exact packet
  · unfold arena; rw [endMem]
    exact View.trans (keep_state writes e.geometry.stateValid
      fun _ st sp => e.geometry.stateApart _ st (stack_in sp)) h.view

end Quic.StreamAcked.ARM64

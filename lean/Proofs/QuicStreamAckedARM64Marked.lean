import Proofs.QuicStreamAckedARM64Branch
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


structure Marked (a : Invocation os) (s : State) : Prop extends Working a s (input a).incoming where
  pc : Located a s 80
  view : View (buffers a) (arena a s) (mark (arena a a.initial) (input a))

theorem Branch.no_fin (h : Branch a s) (v : (input a).fin = 0) : Marked a s := by
  have pc := h.pc
  rw [if_pos v] at pc
  refine ⟨h.toWorking,pc,?_⟩
  rw [mark,if_pos v]
  exact h.view

def markTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨p.entry + 60,4,[]⟩,⟨p.entry + 64,4,[(.write,ptr p k + 48,8)]⟩,
   ⟨p.entry + 68,4,[(.read,ptr p k + 200,8)]⟩,⟨p.entry + 72,4,[]⟩,
   ⟨p.entry + 76,4,[(.write,ptr p k + 200,8)]⟩]

theorem mark_run (e : Loaded l a) (h : Branch a s) (fin : (input a).fin ≠ 0) :
    ∃ t, Steps (buffers a).entry (markTrace (buffers a) (input a).stream) s t ∧ Marked a t := by
  let p := buffers a
  have pc : s.pc = p.entry + 60 := by have eq := h.pc;rw [if_neg fin] at eq;exact eq
  let s15 := scalar s 15
  let s16 := scalar s15 16
  let s17 := scalar s16 17
  let s18 := scalar s17 18
  let s19 := scalar s18 19
  obtain ⟨w1,w2,result,v⟩ := mark_step e h.view fin
  have mid : s16.mem = putFlags a s.mem := by
    change s.mem.write64 (reg s 20 + 48) (reg s 9 ||| 32) = _
    rw [h.ptr,h.flag]; rfl
  have w : MemoryFrame (mutable os.profile p) a.initial.mem s16.mem := by
    rw [mid]; exact h.writes.trans (w1.weaken fun _ => Or.inl)
  have endMem : s19.mem = putHeader a (putFlags a s.mem) := by
    change s16.mem.write64 (reg s 20 + 200)
      (s16.mem.read64 (reg s 20 + 200) ||| 0x8000000000000000) = _
    rw [mid,h.ptr,result]; rfl
  have code : HasImage p.entry s16.mem := by
    apply keep_image w
    · simpa only [p,buffers,e.caller] using e.wrapperImage
    intro i fit
    exact e.geometry.protect_code (address_inside _ e.geometry.codeValid
      (by change i < (p.code os.profile).size;rw [code_size]; exact fit))
  have g16 : Grant s15 16 := by
    change s.mem.canWrite (reg s 20 + 48) 8 = true
    rw [h.ptr,h.writes.writeable]
    exact e.writable _ _ (Or.inl (stream_scope e 48 8 (by decide) (by decide)))
  have g17 : Grant s16 17 := by
    change s16.mem.canRead (reg s 20 + 200) 8 = true
    rw [h.ptr]
    exact w.readable _ _ (e.readable _ _ (Or.inl (stream_scope e 200 8 (by decide) (by decide))))
  have g19 : Grant s18 19 := by
    change s16.mem.canWrite (reg s 20 + 200) 8 = true
    rw [h.ptr,w.writeable]
    exact e.writable _ _ (Or.inl (stream_scope e 200 8 (by decide) (by decide)))
  have pc15 : s15.pc = p.entry + 64 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl
  have pc16 : s16.pc = p.entry + 68 := by
    change s15.pc + 4 = _
    rw [pc15,BitVec.add_assoc]; rfl
  have pc17 : s17.pc = p.entry + 72 := by
    change s16.pc + 4 = _
    rw [pc16,BitVec.add_assoc]; rfl
  have pc18 : s18.pc = p.entry + 76 := by
    change s17.pc + 4 = _
    rw [pc17,BitVec.add_assoc]; rfl
  have pc19 : s19.pc = p.entry + 80 := by
    change s18.pc + 4 = _
    rw [pc18,BitVec.add_assoc]; rfl
  have path := scalarStep (s := s) ⟨15,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := s15) ⟨16,by decide⟩ (h.image e) h.running pc15 g16
      (scalarStep (s := s16) ⟨17,by decide⟩ code h.running pc16 g17
        (scalarStep (s := s17) ⟨18,by decide⟩ code h.running pc17 trivial
          (scalarStep (s := s18) ⟨19,by decide⟩ code h.running pc18 g19 (.stop s19)))))
  refine ⟨s19,?_,⟨⟨h.running,h.sp,?_,?_,?_⟩,h.state,h.ptr,h.start,h.stop⟩,pc19,?_⟩
  · have a15 : reg s15 20 = streamPtr a := h.ptr
    have a16 : reg s16 20 = streamPtr a := h.ptr
    have a18 : reg s18 20 = streamPtr a := h.ptr
    simpa only [markTrace,observe,a15,a16,a18] using path
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n9 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
    have n10 : j ≠ 10#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (10#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (((s.regs.write 9 (reg s 9 ||| 32)).write 10
      (s16.mem.read64 (reg s 20 + 200))).write 10 (reg s17 10 ||| 0x8000000000000000)).read j = _
    simp [RegFile.read,RegFile.write,n9,n10]
  · rw [endMem]; exact h.saved.stateWrite e.geometry (w1.trans w2)
  · rw [endMem]; exact h.writes.trans ((w1.trans w2).weaken fun _ => Or.inl)
  · unfold arena; rw [endMem]; exact v

end Quic.StreamAcked.ARM64

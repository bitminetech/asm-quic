import Proofs.QuicRefAckedARM64Pack
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




def fillTrace (p : Buffers) : List Event :=
  [⟨p.entry+100,4,[(.write,slot p 72,16)]⟩,⟨p.entry+104,4,[(.write,slot p 88,8)]⟩]

theorem fill_run (e : Loaded l a) (h : Params a s) :
    ∃ t, Steps (buffers a).entry (fillTrace (buffers a)) s t ∧ Filled a t := by
  let p := buffers a
  let q := packet a
  let u := scalar s 25
  let t := scalar u 26
  have g := e.geometry
  have aligned : s.sp.toNat % 16 = 0 := by
    have al := g.frame_align (initial_align e)
    rw [frame_base] at al
    rw [h.sp]
    exact al
  have grant : Grant s 25 := by
    refine ⟨spAligned_of_mod s aligned,?_,?_⟩
    · rw [h.sp,h.stack.writeable]
      exact e.writable _ _ (.inr (stack_room g 72 8 (by decide) (by decide)))
    · rw [h.sp,h.stack.writeable,BitVec.add_assoc]
      exact e.writable _ _ (.inr (stack_room g 80 8 (by decide) (by decide)))
  have m : u.mem = putLocal p (putLocal p s.mem 8 q.start) 16 q.length := by
    change (s.mem.write64 (s.sp + 72) (reg s 1)).write64 ((s.sp + 72) + 8) (reg s 2) = _
    rw [h.sp,h.startValue,h.lengthValue,BitVec.add_assoc];rfl
  have w : MemoryFrame (p.stackWrite os.profile).Contains s.mem u.mem := by
    rw [m]
    exact (local_frame g s.mem 8 (by decide) q.start).trans (local_frame g _ 16 (by decide) q.length)
  have grant2 : Grant u 26 := by
    refine ⟨spAligned_of_mod u aligned,?_⟩
    change u.mem.canWrite (s.sp + 88) 8 = true
    rw [h.sp,w.writeable,h.stack.writeable]
    exact e.writable _ _ (.inr (stack_room g 88 8 (by decide) (by decide)))
  have pc : u.pc = p.entry + 104 := by
    change s.pc + 4 = _
    have loc : s.pc = p.entry + 100 := h.pc
    rw [loc,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨25,by decide⟩ (h.image e) h.running h.pc grant
    (scalarStep (s := u) ⟨26,by decide⟩ (image_preserved g (h.image e) w) h.running pc grant2 (.stop t))
  have mem : t.mem = fill a s.mem := by
    change u.mem.write64 (s.sp+88) (reg s 3) = _
    rw [m,h.sp,h.finValue];rfl
  obtain ⟨saved,packed,stack⟩ := h.filled (t := t) g mem
  refine ⟨t,?_,⟨h.running,h.sp,h.fixed,saved,stack.weaken fun _ => Or.inr⟩,?_,h.base,packed,stack⟩
  · have sp : u.sp = frame p := h.sp
    simpa only [observe,fillTrace,sp,h.sp,slot] using path
  · change u.pc + 4 = p.entry + 108
    rw [pc,BitVec.add_assoc];rfl

end Quic.RefAcked.ARM64

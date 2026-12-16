import Proofs.QuicRefLostARM64Pack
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




def fillTrace (p : Buffers) : List Event :=
  [⟨p.entry+260,4,[]⟩,⟨p.entry+264,4,[(.write,slot p 64,16)]⟩,⟨p.entry+268,4,[(.write,slot p 80,8)]⟩]

theorem fill_run (e : Loaded l a) (h : Params a s) :
    ∃ t, Steps (buffers a).entry (fillTrace (buffers a)) s t ∧ Filled a t := by
  let p := buffers a
  let q := packet a
  let w := scalar s 65
  let u := scalar w 66
  let t := scalar u 67
  have g := e.geometry
  have arg : reg w 1 = frame p + 64 := by
    change s.sp + 64 = _
    rw [h.sp]
  have grant : Grant w 66 := by
    change s.mem.canWrite (reg w 1) 8 = true ∧ s.mem.canWrite (reg w 1 + 8) 8 = true
    rw [arg,h.stack.writeable,h.stack.writeable,BitVec.add_assoc]
    exact ⟨e.writable _ _ (.inr (stack_room g 64 8 (by decide) (by decide))),
      e.writable _ _ (.inr (stack_room g 72 8 (by decide) (by decide)))⟩
  have m : u.mem = putLocal p (putLocal p s.mem 0 q.first) 8 q.stop := by
    change (s.mem.write64 (reg w 1) (reg s 9)).write64 (reg w 1 + 8) (reg s 10) = _
    rw [arg,h.startValue,h.stopValue,BitVec.add_assoc];rfl
  have writes : MemoryFrame (p.stackWrite os.profile).Contains s.mem u.mem := by
    rw [m]
    exact (local_frame g s.mem 0 (by decide) q.first).trans (local_frame g _ 8 (by decide) q.stop)
  have grant2 : Grant u 67 := by
    change u.mem.canWrite (reg w 1 + 16) 8 = true
    rw [arg,writes.writeable,h.stack.writeable,BitVec.add_assoc]
    exact e.writable _ _ (.inr (stack_room g 80 8 (by decide) (by decide)))
  have pc1 : w.pc = p.entry + 264 := by
    change s.pc + 4 = _
    have loc : s.pc = p.entry + 260 := h.pc
    rw [loc,BitVec.add_assoc];rfl
  have pc2 : u.pc = p.entry + 268 := by
    change w.pc + 4 = _
    rw [pc1,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨65,by decide⟩ (h.image e) h.running h.pc trivial
    (scalarStep (s := w) ⟨66,by decide⟩ (h.image e) h.running pc1 grant
      (scalarStep (s := u) ⟨67,by decide⟩ (image_preserved g (h.image e) writes) h.running pc2 grant2 (.stop t)))
  have mem : t.mem = fill a s.mem := by
    change u.mem.write64 (reg w 1+16) (reg s 11) = _
    rw [m,arg,h.finValue,BitVec.add_assoc];rfl
  obtain ⟨saved,packed,stack⟩ := h.filled (t := t) g mem
  refine ⟨t,?_,⟨h.running,h.sp,?_,saved,stack.weaken fun _ => Or.inr⟩,?_,h.ptr,?_,packed,stack⟩
  · have ptr : reg u 1 = frame p + 64 := arg
    simpa only [observe,fillTrace,ptr,arg,slot,BitVec.add_assoc,BitVec.reduceAdd] using path
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have ne : j ≠ 1#5 := by intro hj;subst j;contradiction
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 1 (s.sp+64)).read j = _
    simp [RegFile.read,RegFile.write,ne]
  · change u.pc + 4 = p.entry + 272
    rw [pc2,BitVec.add_assoc];rfl
  · cases os <;> exact arg

end Quic.RefLost.ARM64

import Proofs.QuicDetectLossARM64Seeds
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
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def initTrace (p : Buffers) : List Event :=
  [⟨p.entry+164,4,[]⟩,⟨p.entry+168,4,[]⟩,⟨p.entry+172,4,[(.write,frame p+144,16)]⟩,
    ⟨p.entry+176,4,[(.write,frame p+160,8)]⟩]

theorem init_run (e : Loaded l a) (h : WithCutoff a s) :
    ∃ t, Steps (buffers a).entry (initTrace (buffers a)) s t ∧ Initialized a t 180 := by
  let p := buffers a
  let u : State := {s with regs := s.regs.write 26 0,pc := s.pc+4}
  let v : State := {u with regs := u.regs.write 24 0,pc := u.pc+4}
  let w : State := {v with mem := (s.mem.write64 (s.sp+144) 0).write64 (s.sp+144+8) 0,pc := v.pc+4}
  let t : State := {w with mem := w.mem.write64 (s.sp+160) 0, pc := w.pc+4}
  have image := h.toControl.image e
  have g := e.geometry
  have align : s.spAligned = true := by
    apply spAligned_of_mod
    rw [h.sp]
    have aligned := g.frame_align (initial_align e)
    rw [frame_base] at aligned;exact aligned
  have pair : Grant v 43 := by
    refine ⟨align,?_,?_⟩
    · change s.mem.canWrite (s.sp+144) 8 = true
      rw [h.sp,h.writes.writeable]
      exact e.writable _ _ (.inr (stack_room g 144 8 (by decide) (by decide)))
    · change s.mem.canWrite (s.sp+144+8) 8 = true
      rw [h.sp,h.writes.writeable,BitVec.add_assoc]
      exact e.writable _ _ (.inr (stack_room g 152 8 (by decide) (by decide)))
  have pairMem : w.mem = putLocal p (putLocal p s.mem 32 0) 40 0 := by
    change (s.mem.write64 (s.sp+144) 0).write64 (s.sp+144+8) 0 = _
    simp only [h.sp,putLocal,localWord,slot,p,BitVec.add_assoc]
    <;> rfl
  have writes := (local_frame g s.mem 32 (by decide) 0).trans
    (local_frame g _ 40 (by decide) 0)
  rw [← pairMem] at writes
  have imageW : HasImage p.entry w.mem := by
    apply keep_image writes image
    intro i hi hit
    have inside := address_inside _ g.codeValid (show i < (p.code os.profile).size by rw [code_size];exact hi)
    exact g.protect_code inside (.inr hit)
  have single : Grant w 44 := by
    refine ⟨align,?_⟩
    change w.mem.canWrite (s.sp+160) 8 = true
    rw [h.sp,writes.writeable,h.writes.writeable]
    exact e.writable _ _ (.inr (stack_room g 160 8 (by decide) (by decide)))
  have pcu : u.pc = p.entry + 168 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 172 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pcw : w.pc = p.entry + 176 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 180 := by
    change w.pc + 4 = _
    rw [pcw,BitVec.add_assoc];rfl
  have path :=
    scalarStep (s := s) ⟨41,by decide⟩ image h.running h.pc trivial
      (scalarStep (s := u) ⟨42,by decide⟩ image h.running pcu trivial
        (scalarStep (s := v) ⟨43,by decide⟩ image h.running pcv pair
          (scalarStep (s := w) ⟨44,by decide⟩ imageW h.running pcw single (.stop t))))
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 26 _).write 24 _).read j = _
    simp [RegFile.read,RegFile.write,n24,n26]
  obtain ⟨saved,stack,seeds⟩ := seed_effect e h
  have mem : t.mem = seedWords a s.mem := by
    change w.mem.write64 (s.sp+160) 0 = _
    rw [h.sp,pairMem];rfl
  rw [← mem] at saved stack seeds
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have next : Control a t := ⟨h.running,h.sp,fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  refine ⟨t,?_,⟨next,pct,h.base,h.index,h.connPtr,h.ptr,keep.trans h.view,h.number⟩,h.delay,h.cutoff,rfl,rfl,seeds⟩
  simpa only [initTrace,observe,show v.sp = frame p from h.sp,show w.sp = frame p from h.sp] using path

end Quic.DetectLoss.Machine.ARM64

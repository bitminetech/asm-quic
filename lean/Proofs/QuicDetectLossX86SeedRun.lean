import Proofs.QuicDetectLossX86Seeds
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 550000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def initTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 178,4,[(.write,frame p,8)]⟩,⟨addr p.entry 182,9,[(.write,frame p+24,8)]⟩,
    ⟨addr p.entry 191,9,[(.write,frame p+8,8)]⟩,⟨addr p.entry 200,9,[(.write,frame p+80,8)]⟩,
    ⟨addr p.entry 209,9,[(.write,frame p+88,8)]⟩,⟨addr p.entry 218,9,[(.write,frame p+96,8)]⟩,
    ⟨addr p.entry 227,9,[(.write,frame p+72,8)]⟩]

theorem init_run (e : Loaded l a) (targets : Targets (buffers a)) (h : WithCutoff a s) :
    ∃ t, Steps (buffers a).entry (initTrace (buffers a)) s t ∧ Initialized a t 236 := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp) s.regs.rax, rip := addr p.entry 182}
  let v : Cpu := {s with mem := u.mem.writeSize .q (s.regs.rsp+24) 0, rip := addr p.entry 191}
  let w : Cpu := {s with mem := v.mem.writeSize .q (s.regs.rsp+8) 0, rip := addr p.entry 200}
  let z : Cpu := {s with mem := w.mem.writeSize .q (s.regs.rsp+80) 0, rip := addr p.entry 209}
  let y : Cpu := {s with mem := z.mem.writeSize .q (s.regs.rsp+88) 0, rip := addr p.entry 218}
  let q : Cpu := {s with mem := y.mem.writeSize .q (s.regs.rsp+96) 0, rip := addr p.entry 227}
  let t : Cpu := {s with mem := q.mem.writeSize .q (s.regs.rsp+72) 0, rip := addr p.entry 236}
  obtain ⟨saved,stack,seeds⟩ := seed_effect e h
  have first : slot p 0 = frame p := BitVec.add_zero _
  have mem1 : u.mem = s.mem.writeSize .q (slot p 0) (cutoffW a.input.x) := by
    change s.mem.writeSize .q (s.regs.rsp) s.regs.rax = _
    rw [h.sp,h.cutoff,first]
  have writes1 := scratch_frame e.geometry s.mem 0 (by decide) (cutoffW a.input.x)
  rw [← mem1] at writes1
  have safe1 := h.writes.trans (writes1.weaken fun _ => Or.inr)
  have image1 := Control.image (s := u) ⟨h.running,h.sp,h.fixed,
    by rw [mem1];exact Spills.stackPut h.saved e.geometry _ (by decide) _,safe1⟩ e
  have saves1 : Spills p a.initial u.mem := by rw [mem1];exact Spills.stackPut h.saved e.geometry _ (by decide) _
  have mem2 : v.mem = u.mem.writeSize .q (slot p 24) 0 := by
    change u.mem.writeSize .q (s.regs.rsp+24) 0 = _
    rw [h.sp];rfl
  have writes2 := scratch_frame e.geometry u.mem 24 (by decide) 0
  rw [← mem2] at writes2
  have safe2 := safe1.trans (writes2.weaken fun _ => Or.inr)
  have image2 := Control.image (s := v) ⟨h.running,h.sp,h.fixed,
    by rw [mem2];exact Spills.stackPut saves1 e.geometry _ (by decide) _,safe2⟩ e
  have saves2 : Spills p a.initial v.mem := by rw [mem2];exact Spills.stackPut saves1 e.geometry _ (by decide) _
  have mem3 : w.mem = v.mem.writeSize .q (slot p 8) 0 := by
    change v.mem.writeSize .q (s.regs.rsp+8) 0 = _
    rw [h.sp];rfl
  have writes3 := scratch_frame e.geometry v.mem 8 (by decide) 0
  rw [← mem3] at writes3
  have safe3 := safe2.trans (writes3.weaken fun _ => Or.inr)
  have image3 := Control.image (s := w) ⟨h.running,h.sp,h.fixed,
    by rw [mem3];exact Spills.stackPut saves2 e.geometry _ (by decide) _,safe3⟩ e
  have saves3 : Spills p a.initial w.mem := by rw [mem3];exact Spills.stackPut saves2 e.geometry _ (by decide) _
  have mem4 : z.mem = w.mem.writeSize .q (slot p 80) 0 := by
    change w.mem.writeSize .q (s.regs.rsp+80) 0 = _
    rw [h.sp];rfl
  have writes4 := scratch_frame e.geometry w.mem 80 (by decide) 0
  rw [← mem4] at writes4
  have safe4 := safe3.trans (writes4.weaken fun _ => Or.inr)
  have image4 := Control.image (s := z) ⟨h.running,h.sp,h.fixed,
    by rw [mem4];exact Spills.stackPut saves3 e.geometry _ (by decide) _,safe4⟩ e
  have saves4 : Spills p a.initial z.mem := by rw [mem4];exact Spills.stackPut saves3 e.geometry _ (by decide) _
  have mem5 : y.mem = z.mem.writeSize .q (slot p 88) 0 := by
    change z.mem.writeSize .q (s.regs.rsp+88) 0 = _
    rw [h.sp];rfl
  have writes5 := scratch_frame e.geometry z.mem 88 (by decide) 0
  rw [← mem5] at writes5
  have safe5 := safe4.trans (writes5.weaken fun _ => Or.inr)
  have image5 := Control.image (s := y) ⟨h.running,h.sp,h.fixed,
    by rw [mem5];exact Spills.stackPut saves4 e.geometry _ (by decide) _,safe5⟩ e
  have saves5 : Spills p a.initial y.mem := by rw [mem5];exact Spills.stackPut saves4 e.geometry _ (by decide) _
  have mem6 : q.mem = y.mem.writeSize .q (slot p 96) 0 := by
    change y.mem.writeSize .q (s.regs.rsp+96) 0 = _
    rw [h.sp];rfl
  have writes6 := scratch_frame e.geometry y.mem 96 (by decide) 0
  rw [← mem6] at writes6
  have safe6 := safe5.trans (writes6.weaken fun _ => Or.inr)
  have image6 := Control.image (s := q) ⟨h.running,h.sp,h.fixed,
    by rw [mem6];exact Spills.stackPut saves5 e.geometry _ (by decide) _,safe6⟩ e
  have mem7 : t.mem = q.mem.writeSize .q (slot p 72) 0 := by
    change q.mem.writeSize .q (s.regs.rsp+72) 0 = _
    rw [h.sp];rfl
  have mem : t.mem = seedWords a s.mem := by
    rw [mem7,mem6,mem5,mem4,mem3,mem2,mem1]
    rfl
  rw [← mem] at saved stack seeds
  have next : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have path :=
    scalarStep (s := s) 178 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 178 ≠ 708) h))
      (scalarStep (s := u) 182 (by decide) image1 rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 182 ≠ 708) h))
        (scalarStep (s := v) 191 (by decide) image2 rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 191 ≠ 708) h))
          (scalarStep (s := w) 200 (by decide) image3 rfl h.running code
            targets.space targets.record targets.retire targets.congestion targets.persistent
            (fun h => False.elim ((by decide : 200 ≠ 708) h))
            (scalarStep (s := z) 209 (by decide) image4 rfl h.running code
              targets.space targets.record targets.retire targets.congestion targets.persistent
              (fun h => False.elim ((by decide : 209 ≠ 708) h))
              (scalarStep (s := y) 218 (by decide) image5 rfl h.running code
                targets.space targets.record targets.retire targets.congestion targets.persistent
                (fun h => False.elim ((by decide : 218 ≠ 708) h))
                (scalarStep (s := q) 227 (by decide) image6 rfl h.running code
                  targets.space targets.record targets.retire targets.congestion targets.persistent
                  (fun h => False.elim ((by decide : 227 ≠ 708) h)) (.stop t)))))))
  refine ⟨t,?_,⟨next,rfl,h.base,h.index,h.connPtr,h.ptr,keep.trans h.view,seeds.ack⟩,h.delay,seeds⟩
  simpa only [initTrace,observe,h.sp,show u.regs.rsp = frame p from h.sp,show v.regs.rsp = frame p from h.sp,show w.regs.rsp = frame p from h.sp,show z.regs.rsp = frame p from h.sp,show y.regs.rsp = frame p from h.sp,show q.regs.rsp = frame p from h.sp] using path

end Quic.DetectLoss.Machine.X86_64

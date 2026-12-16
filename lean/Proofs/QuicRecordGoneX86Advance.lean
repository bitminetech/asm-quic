import Proofs.QuicRecordGoneX86Test
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def advanceTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 233,6,[(.read,frame p+32,8),(.write,frame p+32,8)]⟩,
   ⟨addr p.entry 239,5,[(.read,frame p+8,8),(.write,frame p+8,8)]⟩,⟨addr p.entry 244,2,[]⟩]

theorem advance_run (e : Loaded l a) (targets : Targets (buffers a)) {i : Nat}
    (h : Cursor a s i 233) (hi : i < (frames a).length) :
    ∃ t, Steps (buffers a).entry (advanceTrace (buffers a)) s t ∧
      Cursor a t (i+1) 188 ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have dec : left a i - 1 = left a (i+1) := left_dec hi
  have code := canonical_code e
  let u := scalar p.entry s 233
  let v := scalar p.entry u 239
  let t := scalar p.entry v 244
  have mem : u.mem = putLocal p s.mem 0 (offsetWord a (i+1)) := by
    change s.mem.writeSize .q (s.regs.rsp + 32) (s.mem.readSize .q (s.regs.rsp + 32) + 16) = _
    rw [h.sp,show s.mem.readSize .q (frame p + 32) = offsetWord a i from h.cursor]
    have next : offsetWord a i + 16 = offsetWord a (i+1) := next_frame _ _
    rw [next];rfl
  obtain ⟨hu,vu,cu⟩ := Control.localStore (t := u) (m := arena a s) e h.toControl
    (fun _ _ => rfl) 0 (by decide) _ mem h.running h.sp h.fixed
  have count : getCount p u.mem = left a i := by
    rw [mem,count_keep e.geometry s.mem 0 (by decide)]
    exact h.remaining
  have save : v.mem = putCount p u.mem (left a (i+1)) := by
    change u.mem.writeSize .q (u.regs.rsp + 8) (u.mem.readSize .q (u.regs.rsp + 8) - 1) = _
    rw [hu.sp,show u.mem.readSize .q (frame p+8) = left a i from count,dec];rfl
  obtain ⟨hv,vv,cv⟩ := count_store (t := v) e hu _ save hu.running hu.sp hu.fixed
  have cvPtr : getLocal p v.mem 0 = offsetWord a (i+1) := by
    rw [save,word_keep e.geometry];exact cu
  have path := scalarStep (s := s) 233 (by decide) (h.image e) h.pc h.running code
    targets.space targets.ack targets.loss (fun q => False.elim ((by decide : 233 ≠ 262) q))
    (scalarStep (s := u) 239 (by decide) (hu.image e) rfl hu.running code
      targets.space targets.ack targets.loss (fun q => False.elim ((by decide : 239 ≠ 262) q))
      (scalarStep (s := v) 244 (by decide) (hv.image e) rfl hv.running code
        targets.space targets.ack targets.loss (fun q => False.elim ((by decide : 244 ≠ 262) q)) (.stop t)))
  refine ⟨t,?_,⟨⟨hv.running,hv.sp,hv.fixed,hv.saved,hv.writes⟩,rfl,h.base,h.recPtr,h.connPtr,h.ack,cvPtr,cv⟩,vv.trans vu⟩
  simpa only [advanceTrace,observe,h.sp,hu.sp] using path

end Quic.RecordGone.X86_64
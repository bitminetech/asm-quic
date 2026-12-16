import Proofs.QuicRecordGoneX86PN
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


def spaceSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 94,3,[]⟩,⟨addr p.entry 97,4,[]⟩,⟨addr p.entry 101,4,[]⟩,
   ⟨addr p.entry 105,5,[(.write,frame p + 32,8)]⟩,
   ⟨addr p.entry 110,5,[]⟩,⟨addr p.entry 115,5,[]⟩]

def indexSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 94,3,[]⟩,⟨addr p.entry 97,4,[]⟩,⟨addr p.entry 101,4,[]⟩,
   ⟨addr p.entry 105,5,[(.write,frame p + 32,8)]⟩]

theorem index_setup (e : Loaded l a) (targets : Targets (buffers a))
    (h : Ledger a s 94 (afterFlight (arena a a.initial) (req a))) :
    ∃ y, Steps (buffers a).entry (indexSetup (buffers a)) s y ∧
      Ledger a y 110 (afterFlight (arena a a.initial) (req a)) ∧
      getLocal (buffers a) y.mem 0 = pn a := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 94
  let v := scalar p.entry u 97
  let w := scalar p.entry v 101
  let y := scalar p.entry w 105
  have path := scalarStep (s := s) 94 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 94 ≠ 262) h))
    (scalarStep (s := u) 97 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 97 ≠ 262) h))
      (scalarStep (s := v) 101 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 101 ≠ 262) h))
        (scalarStep (s := w) 105 (by decide) image rfl h.running code
          targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 105 ≠ 262) h)) (.stop y))))
  have sp : w.regs.rsp = frame p := h.sp
  have arg : w.regs.rsi = pn a := by
    change (s.regs.r13 >>> (16 : Nat)) &&& 255 = _
    rw [h.detail,index_bits]
  have mem : y.mem = putLocal p s.mem 0 (pn a) := by
    change s.mem.writeSize .q (w.regs.rsp + 32) w.regs.rsi = _
    rw [sp,arg];rfl
  obtain ⟨hy,vy,rd⟩ := Control.localStore (t := y) e h.toControl h.view 0 (by decide)
    (pn a) mem h.running h.sp h.fixed
  refine ⟨y,?_,⟨hy,rfl,h.base,h.recPtr,h.connPtr,h.ack,h.detail,vy⟩,rd⟩
  simpa only [indexSetup,observe,sp] using path

theorem space_start (e : Loaded l a) (targets : Targets (buffers a))
    (h : Ledger a s 94 (afterFlight (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have code := canonical_code e
  obtain ⟨y,path,hy,rd⟩ := index_setup e targets h
  let z := scalar p.entry y 110
  let t := scalar p.entry z 115
  have after := scalarStep (s := y) 110 (by decide) (hy.image e) hy.pc hy.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 110 ≠ 262) h))
    (scalarStep (s := z) 115 (by decide) (hy.image e) rfl hy.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 115 ≠ 262) h)) (.stop t))
  have c : Control a t := ⟨hy.running,hy.sp,hy.fixed,hy.saved,hy.writes⟩
  obtain ⟨call,entered,view⟩ := launch_site e targets c .space rfl
  have run : Steps (buffers a).entry (spaceSetup (buffers a)) s t := by
    simpa only [spaceSetup,indexSetup,observe,List.cons_append,List.nil_append] using path.append after
  refine ⟨_,run.append call,entered,hy.base,hy.recPtr,hy.connPtr,hy.ack,hy.detail,?_,?_,?_,
    view.trans hy.view⟩
  · change y.regs.rsp + 32 = _
    rw [hy.sp,local_arg];rfl
  · change z.regs.rsp + 40 = _
    rw [show z.regs.rsp = frame p from hy.sp,local_output];rfl
  · exact (pushed_keep p t.mem (linkPC p .space) (i := 32) (by decide)).trans rd

end Quic.RecordGone.X86_64
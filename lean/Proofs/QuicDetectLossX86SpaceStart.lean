import Proofs.QuicDetectLossX86PN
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def spaceSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 37,3,[]⟩,
   ⟨addr p.entry 40,5,[(.write,frame p + 48,8)]⟩,
   ⟨addr p.entry 45,5,[]⟩,⟨addr p.entry 50,5,[]⟩]

def indexSetup (p : Buffers) : List Event :=
  [⟨addr p.entry 37,3,[]⟩,
   ⟨addr p.entry 40,5,[(.write,frame p + 48,8)]⟩]

theorem index_setup (e : Loaded l a) (targets : Targets (buffers a))
    (h : Selected a s 37) :
    ∃ y, Steps (buffers a).entry (indexSetup (buffers a)) s y ∧
      Selected a y 45 ∧
      getLocal (buffers a) y.mem 0 = space a := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let w := scalar p.entry s 37
  let y := scalar p.entry w 40
  have path := scalarStep (s := s) 37 (by decide) image h.pc h.running code
    targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h;contradiction)
    (scalarStep (s := w) 40 (by decide) image rfl h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent (by intro h;contradiction) (.stop y))
  have sp : w.regs.rsp = frame p := h.sp
  have arg : w.regs.rsi = space a := h.index
  have mem : y.mem = putLocal p s.mem 0 (space a) := by
    change s.mem.writeSize .q (w.regs.rsp + 48) w.regs.rsi = _
    rw [sp,arg];rfl
  obtain ⟨hy,vy,rd⟩ := Control.localStore (t := y) e h.toControl h.view 0 (by decide)
    (space a) mem h.running h.sp h.fixed
  refine ⟨y,?_,⟨hy,rfl,h.base,h.index,h.connPtr,vy⟩,rd⟩
  simpa only [indexSetup,observe,sp] using path

theorem space_start (e : Loaded l a) (valid : a.input.x.space ≤ 2) (targets : Targets (buffers a))
    (h : Selected a s 37) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have bound : (space a).toNat < 3 := by rw [show (space a).toNat = _ from a.input.space_nat]; exact Nat.lt_succ_of_le valid
  have code := canonical_code e
  obtain ⟨y,path,hy,rd⟩ := index_setup e targets h
  let z := scalar p.entry y 45
  let t := scalar p.entry z 50
  have after := scalarStep (s := y) 45 (by decide) (hy.image e) hy.pc hy.running code
    targets.space targets.record targets.retire targets.congestion targets.persistent (fun h => False.elim ((by decide : 45 ≠ 708) h))
    (scalarStep (s := z) 50 (by decide) (hy.image e) rfl hy.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent (fun h => False.elim ((by decide : 50 ≠ 708) h)) (.stop t))
  have c : Control a t := ⟨hy.running,hy.sp,hy.fixed,hy.saved,hy.writes⟩
  obtain ⟨call,entered,view⟩ := launch_site e targets c .space rfl
  have run : Steps (buffers a).entry (spaceSetup (buffers a)) s t := by
    simpa only [spaceSetup,indexSetup,observe,List.cons_append,List.nil_append] using path.append after
  refine ⟨_,run.append call,entered,hy.base,hy.index,hy.connPtr,?_,?_,bound,?_,
    view.trans hy.view⟩
  · change y.regs.rsp + 48 = _
    rw [hy.sp,local_arg];rfl
  · change z.regs.rsp + 56 = _
    rw [show z.regs.rsp = frame p from hy.sp,local_output];rfl
  · exact (pushed_keep p t.mem (linkPC p .space) (i := 48) (by decide)).trans rd

end Quic.DetectLoss.Machine.X86_64

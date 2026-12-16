import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86StageIndex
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def recordLaunchTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 314,3,[]⟩,⟨addr p.entry 317,5,[]⟩,⟨addr p.entry 322,5,[]⟩]

theorem recordLaunch_run (e : Loaded l a) (targets : Targets (buffers a))
    {i : Nat} (more : i < a.input.x.occupied.length) (h : Scanning a s i 314)
    (idx : getWork (buffers a) s.mem 0 = BitVec.ofNat 64 i) :
    ∃ t, Steps (buffers a).entry (recordLaunchTrace (buffers a) ++ [callEvent (buffers a) .record]) s t ∧
      RecordStart a t i := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with rdi := s.regs.rbx},rip := addr p.entry 317}
  let v : Cpu := {u with regs := {u.regs with rsi := u.regs.rsp+32},rip := addr p.entry 322}
  let t : Cpu := {v with regs := {v.regs with rdx := v.regs.rsp+40},rip := addr p.entry 327}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (recordLaunchTrace p) s t :=
    scalarStep (s := s) 314 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 314 ≠ 708) h))
      (scalarStep (s := u) 317 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 317 ≠ 708) h))
        (scalarStep (s := v) 322 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 322 ≠ 708) h)) (.stop t)))
  have ct : Control a t := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨call,entered,view⟩ := launch_site e targets ct .record rfl
  have keep (i : Nat) (fit : i+8 ≤ 176) :
      (launch p .record t).mem.readSize .q (slot p i) = s.mem.readSize .q (slot p i) :=
    pushed_keep p s.mem (linkPC p .record) fit
  refine ⟨_,path.append call,entered,more,h.progress.reframe view,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (keep 16 (by decide)).trans h.number,
    h.delay,
    (keep 0 (by decide)).trans h.cutoff,
    (keep 24 (by decide)).trans h.latest,
    (keep 8 (by decide)).trans h.cursor,
    (keep 80 (by decide)).trans h.first,
    (keep 88 (by decide)).trans h.last,
    (keep 96 (by decide)).trans h.span,
    (keep 64 (by decide)).trans h.history,
    (keep 72 (by decide)).trans h.remaining,h.connPtr,?_,?_,(keep 32 (by decide)).trans idx⟩
  · change s.regs.rsp+32 = _
    rw [h.sp];rfl
  · change s.regs.rsp+40 = _
    rw [h.sp];rfl

end Quic.DetectLoss.Machine.X86_64

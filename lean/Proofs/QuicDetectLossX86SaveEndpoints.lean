import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86ChooseStart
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

def saveEndpointsTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 565,5,[(.write,frame p+80,8)]⟩,⟨addr p.entry 570,5,[(.write,frame p+88,8)]⟩]

theorem saveEndpoints_run (e : Loaded l a) (targets : Targets (buffers a)) (h : Tracking a s i item 565 q)
    {st : SpanSweep} (first : s.regs.r9 = earliestW (some st)) (time : s.regs.r8 = lastW (some st))
    (prior : bestW (some st) = bestW q.2) :
    ∃ t, Steps (buffers a).entry (saveEndpointsTrace (buffers a)) s t ∧
      Tracking a t i item 575 (q.1,some st) ∧ t.regs.r8 = lastW (some st) ∧
      t.regs.r9 = earliestW (some st) := by
  let p := buffers a
  let b := earliestW (some st)
  let n := lastW (some st)
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.r9,rip := addr p.entry 570}
  let t : Cpu := {u with mem := u.mem.writeSize .q (s.regs.rsp+88) s.regs.r8,rip := addr p.entry 575}
  have image := h.toControl.image e
  have code := canonical_code e
  have mem0 : u.mem = putLocal p s.mem 32 b := by
    change s.mem.writeSize .q (s.regs.rsp+80) s.regs.r9 = _
    rw [h.sp,first];rfl
  have writes0 := local_frame e.geometry s.mem 32 (by decide) b
  have sp := h.saved.put e.geometry 32 (by decide) b
  rw [← mem0] at writes0 sp
  have imageU := Control.image (s := u) ⟨h.running,h.sp,h.fixed,sp,h.writes.trans (writes0.weaken fun _ => Or.inr)⟩ e
  have path :=
    scalarStep (s := s) 565 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 565 ≠ 708) h))
      (scalarStep (s := u) 570 (by decide) imageU rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 570 ≠ 708) h)) (.stop t))
  have mem : t.mem = putLocal p (putLocal p s.mem 32 b) 40 n := by
    change u.mem.writeSize .q (s.regs.rsp+88) s.regs.r8 = _
    rw [h.sp,time,mem0];rfl
  have g := e.geometry
  have saved := (h.saved.put g 32 (by decide) b).put g 40 (by decide) n
  have stack := (local_frame g s.mem 32 (by decide) b).trans (local_frame g _ 40 (by decide) n)
  rw [← mem] at saved stack
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have next : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have safe (j : Nat) (fit : j+8 ≤ 120) (apart : j+8 ≤ 80 ∨ 88+8 ≤ j) :
      t.mem.readSize .q (slot p j) = s.mem.readSize .q (slot p j) := by
    rw [mem]
    unfold putLocal localWord slot
    rw [stack_keep g _ j (48+40) (by omega) (by decide) (by omega)]
    exact stack_keep g _ j (48+32) (by omega) (by decide) (by omega) _
  have low : getLocal p t.mem 32 = b := by
    rw [mem,local_keep g _ 40 32 (by decide) (by decide) (by decide),local_written g _ 32 (by decide)]
  have high : getLocal p t.mem 40 = n := by rw [mem,local_written g _ 40 (by decide)]
  refine ⟨t,?_,⟨next,rfl,h.atSlot,h.progress.reframe keep,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (safe 16 (by decide) (by decide)).trans h.number,
    h.delay,
    (safe 0 (by decide) (by decide)).trans h.cutoff,
    (safe 24 (by decide) (by decide)).trans h.latest,
    (safe 8 (by decide) (by decide)).trans h.cursor,
    low,
    high,
    by change _ = bestW (some st);rw [prior];exact (safe 96 (by decide) (by decide)).trans h.span,
    (safe 64 (by decide) (by decide)).trans h.history,
    (safe 72 (by decide) (by decide)).trans h.remaining,
    h.record⟩,
    time,first⟩
  simpa only [saveEndpointsTrace,observe,h.sp,show u.regs.rsp = frame p from h.sp] using path

end Quic.DetectLoss.Machine.X86_64

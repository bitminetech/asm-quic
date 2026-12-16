import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86HistoryWords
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

structure ScanReady (a : Invocation os) (s : Cpu) : Prop extends ClockState a s 291 where
  delay : s.regs.r13 = delayW a.input.x
  history : s.mem.readSize .q (slot (buffers a) 64) = historyPtr (buffers a) a.input.ring
  cutoff : s.mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : s.mem.readSize .q (slot (buffers a) 24) = 0
  cursor : s.mem.readSize .q (slot (buffers a) 8) = 0
  first : s.mem.readSize .q (slot (buffers a) 80) = 0
  last : s.mem.readSize .q (slot (buffers a) 88) = 0
  span : s.mem.readSize .q (slot (buffers a) 96) = 0
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 a.input.x.history.length

def saveTrace (p : Buffers) : List Event := [⟨addr p.entry 286,5,[(.write,frame p+64,8)]⟩]

theorem saveHistory_run (e : Loaded l a) (targets : Targets (buffers a)) (h : HistoryWords a s) :
    ∃ t, Steps (buffers a).entry (saveTrace (buffers a)) s t ∧ ScanReady a t := by
  let p := buffers a
  let b := historyPtr p a.input.ring
  have image := h.toControl.image e
  have code := canonical_code e
  let t : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax, rip := addr p.entry 291}
  have path :=
    scalarStep (s := s) 286 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 286 ≠ 708) h)) (.stop t)
  have mem : t.mem = s.mem.writeSize .q (slot p 64) b := by
    change s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax = _
    rw [h.sp,h.history];rfl
  have stack := scratch_frame e.geometry s.mem 64 (by decide) b
  have saved := h.saved.stackPut e.geometry 64 (by decide) b
  have read := scratch_written e.geometry s.mem 64 (by decide) b
  rw [← mem] at stack saved read
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have prior (i : Nat) (fit : i+8 ≤ 120) (apart : 64+8 ≤ i ∨ i+8 ≤ 64) :
      t.mem.readSize .q (slot p i) = s.mem.readSize .q (slot p i) := by
    rw [mem];exact scratch_keep e.geometry _ 64 i (by decide) fit apart b
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,
    rfl,h.base,h.index,h.connPtr,h.ptr,keep.trans h.view,(prior 16 (by decide) (by decide)).trans h.number⟩,
    h.delay,read,
    (prior 0 (by decide) (by decide)).trans h.cutoff,
    (prior 24 (by decide) (by decide)).trans h.latest,
    (prior 8 (by decide) (by decide)).trans h.cursor,
    (prior 80 (by decide) (by decide)).trans h.first,
    (prior 88 (by decide) (by decide)).trans h.last,
    (prior 96 (by decide) (by decide)).trans h.span,
    (prior 72 (by decide) (by decide)).trans h.remaining⟩
  simpa only [saveTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.X86_64

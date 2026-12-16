import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SaveEndpoints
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

def writeBestTrace (p : Buffers) : List Event := [⟨addr p.entry 585,5,[(.write,frame p+96,8)]⟩]

theorem writeBest_run (e : Loaded l a) (targets : Targets (buffers a)) {st result : SpanSweep}
    (h : Tracking a s i item 585 (rows,some st))
    (lo : result.earliest = st.earliest) (hi : result.last = st.last)
    (value : s.regs.r8 = bestW (some result)) :
    ∃ t, Steps (buffers a).entry (writeBestTrace (buffers a)) s t ∧
      Tracking a t i item 590 (rows,some result) := by
  let p := buffers a
  let val := bestW (some result)
  let t : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.r8,rip := addr p.entry 590}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 585 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 585 ≠ 708) h)) (.stop t)
  have mem : t.mem = putLocal p s.mem 48 val := by
    change s.mem.writeSize .q (s.regs.rsp+96) s.regs.r8 = _
    rw [h.sp,value];rfl
  have g := e.geometry
  have saved := h.saved.put g 48 (by decide) val
  have stack := local_frame g s.mem 48 (by decide) val
  have best := local_written g s.mem 48 (by decide) val
  rw [← mem] at saved stack best
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have next : Control a t := ⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩
  have safe (j : Nat) (fit : j+8 ≤ 96) :
      t.mem.readSize .q (slot p j) = s.mem.readSize .q (slot p j) := by
    rw [mem];exact scratch_keep e.geometry _ 96 j (by decide) (by omega) (by omega) _
  have firstEq : earliestW (some result) = earliestW (some st) :=
    congrArg (BitVec.ofNat 64) lo
  have lastEq : lastW (some result) = lastW (some st) :=
    congrArg (BitVec.ofNat 64) hi
  refine ⟨t,?_,⟨next,rfl,h.atSlot,h.progress.reframe keep,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (safe 16 (by decide)).trans h.number,
    h.delay,
    (safe 0 (by decide)).trans h.cutoff,
    (safe 24 (by decide)).trans h.latest,
    (safe 8 (by decide)).trans h.cursor,
    ((safe 80 (by decide)).trans h.first).trans firstEq.symm,
    ((safe 88 (by decide)).trans h.last).trans lastEq.symm,
    best,
    (safe 64 (by decide)).trans h.history,
    (safe 72 (by decide)).trans h.remaining,
    h.record⟩⟩
  simpa only [writeBestTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.X86_64

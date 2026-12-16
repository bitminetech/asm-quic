import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossARM64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64RecordEvidence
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordEvidence.workWrite (ev : RecordEvidence a s t item) :
    t.mem = putWork (buffers a) s.mem 8 (BitVec.ofNat 64 item.offset) := by
  have mem := ev.mem
  rw [Buffers.lookupOut,work_output] at mem
  exact mem

theorem RecordEvidence.fixed (ev : RecordEvidence a s t item) (h : RecordStart a s i) :
    Fixed a t := by
  refine ⟨(congrArg State.vregs ev.ambient).trans h.fixed.1,?_⟩
  intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
  refine Eq.trans (ev.keeps j ?_ ?_ ?_)
    (h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30)
  all_goals intro bad;subst j;contradiction

theorem RecordEvidence.found (ev : RecordEvidence a s t item) (e : Loaded l a) (h : RecordStart a s i) :
    Scanning a t i 256 ∧ getWork (buffers a) t.mem 8 = BitVec.ofNat 64 item.offset := by
  have g := e.geometry
  have mem := ev.workWrite
  have spills := h.saved.workPut g 8 (by decide) (BitVec.ofNat 64 item.offset)
  have stack := work_frame g s.mem 8 (by decide) (BitVec.ofNat 64 item.offset)
  have read := work_written g s.mem 8 (by decide) (BitVec.ofNat 64 item.offset)
  rw [← mem] at spills stack read
  have wr := h.writes.trans (stack.weaken fun _ => Or.inr)
  have view : View (buffers a) (arena a t) (arena a s) :=
    keep_state stack g.stateValid fun _ st hit => g.stateApart _ st (stack_in hit)
  have first := work_keep g s.mem 8 144 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have last := work_keep g s.mem 8 152 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have span := work_keep g s.mem 8 160 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have history := work_keep g s.mem 8 128 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have remaining := work_keep g s.mem 8 136 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  rw [← mem] at first last span history remaining
  refine ⟨⟨⟨ev.live,ev.sp.trans h.sp,ev.fixed h,spills,wr⟩,ev.pc,Nat.le_of_lt h.bound,h.progress.reframe view,
    (ev.keeps 27 (by decide) (by decide) (by decide)).trans h.base,
    (ev.keeps 20 (by decide) (by decide) (by decide)).trans h.index,
    (ev.keeps 19 (by decide) (by decide) (by decide)).trans h.connPtr,
    (ev.keeps 21 (by decide) (by decide) (by decide)).trans h.ptr,
    (ev.keeps 25 (by decide) (by decide) (by decide)).trans h.number,
    (ev.keeps 22 (by decide) (by decide) (by decide)).trans h.delay,
    (ev.keeps 23 (by decide) (by decide) (by decide)).trans h.cutoff,
    (ev.keeps 26 (by decide) (by decide) (by decide)).trans h.latest,
    (ev.keeps 24 (by decide) (by decide) (by decide)).trans h.cursor,
    first.trans h.first,
    last.trans h.last,
    span.trans h.span,
    history.trans h.history,
    remaining.trans h.remaining⟩,read⟩

theorem RecordStart.resume (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    ∃ t, RecordRun (d.load .record) s (recordTrace a) t ∧
      Scanning a t i 256 ∧ getWork (buffers a) t.mem 8 = BitVec.ofNat 64 item.offset := by
  obtain ⟨es,t,run⟩ := h.total e z valid atSlot
  obtain ⟨ev,rfl',_,_⟩ := run.evidence e h valid atSlot
  exact ⟨t,rfl' ▸ run,ev.found e h⟩

end Quic.DetectLoss.Machine.ARM64

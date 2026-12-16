import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossX86RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RecordEvidence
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


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordEvidence.workWrite (ev : RecordEvidence a s t item) :
    t.mem = putWork (buffers a) s.mem 8 (BitVec.ofNat 64 item.offset) := by
  have mem := ev.mem
  rw [Buffers.lookupOut,work_output] at mem
  exact mem

theorem RecordEvidence.found (ev : RecordEvidence a s t item) (e : Loaded l a) (h : RecordStart a s i) :
    Scanning a t i 332 ∧ getWork (buffers a) t.mem 8 = BitVec.ofNat 64 item.offset := by
  have g := e.geometry
  have mem := ev.workWrite
  have spills : Spills (buffers a) a.initial (putWork (buffers a) s.mem 8 (BitVec.ofNat 64 item.offset)) := h.saved.stackPut g 40 (by decide) (BitVec.ofNat 64 item.offset)
  have stack := work_frame g s.mem 8 (by decide) (BitVec.ofNat 64 item.offset)
  have read := work_written g s.mem 8 (by decide) (BitVec.ofNat 64 item.offset)
  rw [← mem] at spills stack read
  have wr := h.writes.trans (stack.weaken fun _ => Or.inr)
  have view : View (buffers a) (arena a t) (arena a s) :=
    keep_state stack g.stateValid fun _ st hit => g.stateApart _ st (stack_in hit)
  have saved := ev.keeps
  have env := ev.ambient
  simp only [RecordAt.X86_64.nonvolatile,RecordAt.X86_64.ambient,Prod.mk.injEq] at saved env
  obtain ⟨rbx,rbp,r12,r13,r14,r15⟩ := saved
  obtain ⟨fs,gs,xmm,mx,mmx,df⟩ := env
  have number := work_keep g s.mem 8 16 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have cutoff := work_keep g s.mem 8 0 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have latest := work_keep g s.mem 8 24 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have cursor := work_keep g s.mem 8 8 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have first := work_keep g s.mem 8 80 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have last := work_keep g s.mem 8 88 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have span := work_keep g s.mem 8 96 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have history := work_keep g s.mem 8 64 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have remaining := work_keep g s.mem 8 72 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  rw [← mem] at number cutoff latest cursor first last span history remaining
  refine ⟨⟨⟨ev.live,?_,?_,spills,wr⟩,ev.pc,Nat.le_of_lt h.bound,h.progress.reframe view,
    r15.trans h.base,
    rbp.trans h.index,
    rbx.trans h.connPtr,
    r12.trans h.ptr,
    number.trans h.number,
    r13.trans h.delay,
    cutoff.trans h.cutoff,
    latest.trans h.latest,
    cursor.trans h.cursor,
    first.trans h.first,
    last.trans h.last,
    span.trans h.span,
    history.trans h.history,
    remaining.trans h.remaining⟩,read⟩
  · rw [ev.sp,h.sp,BitVec.sub_add_cancel]
  · refine Eq.trans ?_ h.fixed
    simp only [Quic.HeapFree.X86_64.ambient,df,fs,gs,xmm,mx,mmx]


theorem RecordStart.resume (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    ∃ t, RecordRun (d.load .record) s (recordTrace a) t ∧
      Scanning a t i 332 ∧ getWork (buffers a) t.mem 8 = BitVec.ofNat 64 item.offset := by
  obtain ⟨es,t,run⟩ := h.total e z valid atSlot
  obtain ⟨ev,rfl',_,_⟩ := run.evidence e h valid atSlot
  exact ⟨t,rfl' ▸ run,ev.found e h⟩

end Quic.DetectLoss.Machine.X86_64

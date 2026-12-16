import Proofs.QuicDetectLossLookupAreas
import Expected.QuicDetectLossRISCV64RecordRaw
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RecordEvidence
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {i : Nat} {item : Expected.Slot}

theorem RecordEvidence.workWrite (ev : RecordEvidence a s t item) (e : Loaded l a) (h : RecordStart a s i) :
    bytes a t = putWork (buffers a) (bytes a s) 8 (BitVec.ofNat 64 item.offset) := by
  unfold putWork
  rw [← work_output]
  have wr := storeBytes e (s := s) (v := (buffers a).lookupOut .linuxRV) e.geometry.lookup_valid (h.outputScope e) 8 (BitVec.ofNat 64 item.offset) rfl
  refine Eq.trans (bytes_mem_congr (a := a) ?_) wr
  change t.mem = (patch (stage l.actualEntry 0 s) (a.physical ((buffers a).lookupOut .linuxRV)) 8
    ((BitVec.ofNat 64 item.offset).setWidth 64)).mem
  rw [BitVec.setWidth_eq]
  exact ev.mem

theorem RecordEvidence.fixed (ev : RecordEvidence a s t item) (e : Loaded l a) (h : RecordStart a s i) :
    CallFrame a t := by
  constructor
  · intro r outside
    have same := ev.keeps r (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
    exact (h.fixed.1 r outside).trans same.symm
  · intro i hi
    rw [ev.mem]
    exact (h.fixed.2 _ hi).trans ((patch_frame e s _ 8 (BitVec.ofNat 64 item.offset) (h.outputScope e)).2 _ hi)
  · intro i hi
    rw [ev.mem]
    exact (patch_frame e s _ 8 (BitVec.ofNat 64 item.offset) (h.outputScope e)).retains i (h.fixed.retains i hi)

theorem RecordEvidence.found (ev : RecordEvidence a s t item) (e : Loaded l a) (h : RecordStart a s i) :
    Scanning a t i 222 ∧ getWork (buffers a) (bytes a t) 8 = BitVec.ofNat 64 item.offset := by
  have g := e.geometry
  have mem := ev.workWrite e h
  have spills := h.saved.workPut g 8 (by decide) (BitVec.ofNat 64 item.offset)
  have stack := work_frame g (bytes a s) 8 (by decide) (BitVec.ofNat 64 item.offset)
  have read := work_written g (bytes a s) 8 (by decide) (BitVec.ofNat 64 item.offset)
  rw [← mem] at spills stack read
  have wr := h.writes.trans (stack.weaken fun _ => Or.inr)
  have view : View (buffers a) (arena a t) (arena a s) :=
    stack.state g
  have first := work_keep g (bytes a s) 8 160 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have last := work_keep g (bytes a s) 8 168 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have span := work_keep g (bytes a s) 8 176 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have history := work_keep g (bytes a s) 8 144 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  have remaining := work_keep g (bytes a s) 8 152 (by decide) (by decide) (by decide) (BitVec.ofNat 64 item.offset)
  rw [← mem] at first last span history remaining
  refine ⟨⟨⟨(ev.keeps .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp,ev.fixed e h,spills,wr⟩,ev.pc,Nat.le_of_lt h.bound,h.progress.reframe view,
    (ev.keeps .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base,
    (ev.keeps .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.index,
    (ev.keeps .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.connPtr,
    ev.scratch,
    (ev.keeps .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ptr,
    (ev.keeps .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.number,
    (ev.keeps .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.delay,
    (ev.keeps .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.cutoff,
    (ev.keeps .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.latest,
    (ev.keeps .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.cursor,
    first.trans h.first,
    last.trans h.last,
    span.trans h.span,
    history.trans h.history,
    remaining.trans h.remaining⟩,read⟩

theorem RecordStart.resume (h : RecordStart a s i) (e : Loaded l a) (z : RecordEnv a d)
    (valid : a.input.x.space ≤ 2) (atSlot : a.input.x.occupied[i]? = some item) :
    ∃ t, RecordRun a (d.load .record) s (recordTrace a) t ∧
      Scanning a t i 222 ∧ getWork (buffers a) (bytes a t) 8 = BitVec.ofNat 64 item.offset := by
  obtain ⟨es,t,run⟩ := h.total e z valid atSlot
  obtain ⟨ev,rfl',_,_⟩ := run.evidence e h valid atSlot
  exact ⟨t,rfl' ▸ run,ev.found e h⟩

end Quic.DetectLoss.Machine.RISCV64

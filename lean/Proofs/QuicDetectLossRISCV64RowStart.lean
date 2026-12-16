import Proofs.QuicDetectLossRowData
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SampleCheck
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


variable {i off : Nat} {item : Expected.Slot}

variable {q : List HistoryEntry × Option SpanSweep}

variable {rows : List HistoryEntry} {row : HistoryEntry} {bar : Address}

structure RowScan (a : Invocation) (s : RAMMachine) (i : Nat) (item : Expected.Slot)
    (off : Nat) (q : List HistoryEntry × Option SpanSweep) (rows : List HistoryEntry) (bar : Address) : Prop
    extends Tracking a s i item off q where
  tail : TailRows a.input.x rows
  time : HasWord s 7 (packetTimeW a.input item)
  addr : HasWord s 5 (rowPtr (buffers a) a.input.ring a.input.x rows)
  count : HasWord s 6 (BitVec.ofNat 64 rows.length)
  barrier : HasWord s 28 (bar)

def rowStartTrace (p : Buffers) : List Event :=
  [event p 348 [(.read,frame p+144,8)],event p 350 [(.read,frame p+152,8)],event p 352]

theorem rowStart_run (e : Loaded l a) (h : Tracking a s i item 348 q)
    (tail : TailRows a.input.x q.1) (time : HasWord s 7 (packetTimeW a.input item)) :
    ∃ t, Steps (buffers a).entry (rowStartTrace (buffers a)) s t ∧ RowScan a t i item 354 q q.1 0 := by
  let p := buffers a
  have pc : At (a := a) l s 348 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  let b := rowPtr p a.input.ring a.input.x q.1
  let count := BitVec.ofNat 64 q.1.length
  have rd := one_load8 (src := 2) (dst := 5) e pc (by decide) (by decide) (by decide)
    (frame p) h.sp 144 rfl (slot p 144) rfl (stackScope e 144 (by decide) (by decide)).1
  have val : mappedBytes (mapping a s) (slot p 144) 8 = b :=
    (mappedWord (v := slot p 144) (stackFit e.geometry (d := 144) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans h.history
  dsimp only at rd
  rw [val] at rd
  let u := regStep l.actualEntry 348 s 5 b
  have cu : At (a := a) l u 350 := rd.2
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have size := one_load8 (src := 2) (dst := 6) e cu (by decide) (by decide) (by decide)
    (frame p) sp 152 rfl (slot p 152) rfl (stackScope e 152 (by decide) (by decide)).1
  have left : mappedBytes (mapping a u) (slot p 152) 8 = count :=
    (mappedWord (v := slot p 152) (stackFit e.geometry (d := 152) (by decide)).2.2
      (show bytes a u = bytes a s from rfl)).trans h.remaining
  dsimp only at size
  rw [left] at size
  let v := regStep l.actualEntry 350 u 6 count
  have cv : At (a := a) l v 352 := size.2
  have li := one_addi (src := 0) (dst := 28) e cv (by decide) (by decide) (by decide) 0 rfl 0 rfl
  let t := regStep l.actualEntry 352 v 28 0
  have ct : At (a := a) l t 354 := li.2
  have head : HasWord u 5 b := word_set (by decide) _
  have len : HasWord v 6 count := word_set (by decide) _
  refine ⟨t,?_,⟨⟨⟨regStep_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact ct.pc,h.atSlot,h.progress,
    regStep_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.regStep,
    regStep_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    regStep_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,
    tail,
    regStep_keeps (regStep_keeps (regStep_keeps (time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (regStep_keeps (head) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (len) (by decide) (by decide) (by decide),
    word_set (by decide) _⟩⟩
  have xs : s.regs.get? .x2 = some (frame p) := h.sp
  have xu : u.regs.get? .x2 = some (frame p) := sp
  simpa only [rowStartTrace,event,buffer_entry e,observe,reg,xs,xu,Option.getD_some,
    List.cons_append,List.nil_append] using rd.1.append (size.1.append li.1)

end Quic.DetectLoss.Machine.RISCV64

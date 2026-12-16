import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RowAck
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

def rowAdvanceTrace (p : Buffers) := [event p 380,event p 382,event p 384]

theorem rowAdvance_run (e : Loaded l a)
    (h : RowScan a s i item 380 q (row :: rows) bar) :
    ∃ t, Steps (buffers a).entry (rowAdvanceTrace (buffers a)) s t ∧
      RowScan a t i item 354 q rows bar := by
  let p := buffers a
  have advance := h.tail.advance p a.input.ring
  have count := rows_count_step row rows
  let b := rowPtr p a.input.ring a.input.x (row :: rows)
  let len := BitVec.ofNat 64 (row :: rows).length
  have pc : At (a := a) l s 380 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have add := one_addi (src := 5) (dst := 5) e pc (by decide) (by decide) (by decide)
    b h.addr 24 rfl
  let u := regStep l.actualEntry 380 s 5 (b+24)
  have cu : At (a := a) l u 382 := add.2
  have dec := one_addi (src := 6) (dst := 6) e cu (by decide) (by decide) (by decide)
    len (regStep_keeps h.count (by decide) (by decide) (by decide)) (-1) rfl
  let v := regStep l.actualEntry 382 u 6 (len+(-1))
  have cv : At (a := a) l v 384 := dec.2
  have jump := one_jal (dest := 354) e cv (by decide) (-30) rfl (pc_relative _ _ rfl) (by decide)
  have ptr : HasWord u 5 (rowPtr p a.input.ring a.input.x rows) := by
    rw [← advance];exact word_set (by decide) _
  have val : HasWord v 6 (BitVec.ofNat 64 rows.length) := by
    rw [← count,BitVec.sub_eq_add_neg];exact word_set (by decide) _
  unfold rowAdvanceTrace event
  rw [buffer_entry e]
  exact ⟨_,add.1.append (dec.1.append jump.1),⟨⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),jump.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact jump.2.pc,h.atSlot,h.progress,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
    h.tail.tail,
    jump_keeps (regStep_keeps (regStep_keeps (h.time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (val) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.barrier) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩⟩

end Quic.DetectLoss.Machine.RISCV64

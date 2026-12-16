import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64RowCompare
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

def rowAckTrace (p : Buffers) (b : Address) (ack : Bool) :=
  [event p 366 [(.read,b+16,8)],event p 370,event p 374] ++ if ack then [event p 378] else []

theorem rowAck_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (h : RowScan a s i item 366 q (row :: rows) bar) (stamp : HasWord s 29 (rowTime row)) :
    ∃ t, Steps (buffers a).entry (rowAckTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows)) row.acknowledged) s t ∧
      RowScan a t i item 380 q (row :: rows) (if row.acknowledged then rowTime row else bar) := by
  let p := buffers a
  let b := rowPtr (buffers a) a.input.ring a.input.x (row :: rows)
  have f : Field p (b+16) (rowOffset a.input.ring a.input.x (row :: rows)+16) :=
    a.input.rowField valid h.atSlot h.tail 16 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).rowWord valid store h.atSlot h.tail 16 (by decide)
  have val := (prior_word (s := s) same e f).trans stable
  have flag := (a.input.historyData valid h.atSlot h.tail).2.2
  have pc : At (a := a) l s 366 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have grant : canRead p (b+16) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load8 (src := 5) (dst := 30) e pc (by decide) (by decide) (by decide)
    b h.addr 16 rfl (b+16) rfl grant
  dsimp only at rd
  rw [val] at rd
  let w := rowInfo a.input (row :: rows)
  let u := regStep l.actualEntry 366 s 30 w
  have cu : At (a := a) l u 370 := rd.2
  have mask := one_andi (src := 30) (dst := 30) e cu (by decide) (by decide) (by decide)
    w (word_set (by decide) _) 4 rfl
  let v := regStep l.actualEntry 370 u 30 (w &&& 4)
  have cv : At (a := a) l v 374 := mask.2
  have br := one_branch (lhs := 30) (rhs := 0) (target := 380) e cv (by decide)
    .eq 6 (w &&& 4) 0 (by decide) (by decide)
    (word_set (by decide) _) rfl rfl (pc_relative _ _ rfl) (by decide)
  have zero : w &&& 4 = 0 ↔ row.acknowledged = false := by rw [← flag];simp [bne,w]
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [decide_eq_true_eq,beq_iff_eq,zero] at br
  have x : s.regs.get? .x5 = some b := h.addr
  unfold rowAckTrace event
  rw [buffer_entry e]
  cases ack : row.acknowledged with
  | false =>
    rw [if_pos ack,if_pos ack] at br
    simp only [Bool.false_eq_true,if_false,List.append_nil]
    refine ⟨_,?_,⟨⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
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
    h.tail,
    jump_keeps (regStep_keeps (regStep_keeps (h.time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.addr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.count) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.barrier) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using
      rd.1.append (mask.1.append br.1)
  | true =>
    have yes : ¬row.acknowledged = false := by simp [ack]
    rw [if_neg yes,if_neg yes] at br
    simp only [if_true]
    have mv := move_reg (src := 29) (dst := 28) e br.2 (by decide) (by decide) (by decide)
      (rowTime row) (skip_keeps (regStep_keeps (regStep_keeps (stamp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) rfl
    refine ⟨_,?_,⟨⟨⟨regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),mv.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact mv.2.pc,h.atSlot,h.progress,
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.skipStep.regStep,
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,
    h.tail,
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.time) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.addr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.count) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    word_set (by decide) _⟩⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using
      rd.1.append (mask.1.append (br.1.append mv.1))

end Quic.DetectLoss.Machine.RISCV64

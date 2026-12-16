import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RowCompare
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

open Quic.HeapFree.X86_64 (logic)

private theorem ackBit (m : Mem) (b : Address) :
    (m.readSize .b b &&& 4 != 0) = (m.readSize .q b &&& 4 != 0) := by
  have lo : m.readSize .b b = (m.read b).setWidth 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  refine (RingTidy.mask_bit (m.readSize .b b) 2 (by decide)).trans ?_
  refine Eq.trans ?_ (RingTidy.mask_bit (m.readSize .q b) 2 (by decide)).symm
  rw [lo]
  change _ = (m.readN b 8).getLsbD 2
  rw [Mem.readN]
  simp

def rowAckTrace (p : Buffers) (b : Address) (ack : Bool) : List Event :=
  [⟨addr p.entry 508,5,[(.read,b+16,1)]⟩,⟨addr p.entry 513,2,[]⟩] ++
    if ack then [⟨addr p.entry 515,3,[]⟩] else []

theorem rowAck_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2) (store : Storage a.input)
    (h : RowScan a s i item 508 q (row :: rows) bar) (stamp : s.regs.r11 = rowTime row) :
    ∃ t, Steps (buffers a).entry (rowAckTrace (buffers a) (rowPtr (buffers a) a.input.ring a.input.x (row :: rows)) row.acknowledged) s t ∧
      RowScan a t i item 518 q (row :: rows) (if row.acknowledged then rowTime row else bar) := by
  let p := buffers a
  let b := rowPtr (buffers a) a.input.ring a.input.x (row :: rows)
  have f : Field p (b+16) (rowOffset a.input.ring a.input.x (row :: rows)+16) :=
    a.input.rowField valid h.atSlot h.tail 16 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).rowWord valid store h.atSlot h.tail 16 (by decide)
  have val := (prior_word (s := s) same e f).trans stable
  have flag := (a.input.historyData valid h.atSlot h.tail).2.2
  let bits := s.mem.readSize .b (s.regs.r9+16) &&& 4
  let u : Cpu := {logic s .b bits with rip := addr p.entry 513}
  let v : Cpu := {u with rip := addr p.entry (if u.flags.zf then 518 else 515)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 508 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 508 ≠ 708) h))
      (scalarStep (s := u) 513 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 513 ≠ 708) h)) (.stop v))
  have z : (!u.flags.zf) = row.acknowledged := by
    have data : (bits != 0) = row.acknowledged := by
      unfold bits
      rw [ackBit,h.addr,val];exact flag
    rw [← data]
    change (!(Flags.logic .b bits s.undefBit.1 s.flags).zf) = _
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,bne,bits,BitVec.and_assoc]
  unfold rowAckTrace
  cases ack : row.acknowledged with
  | false =>
    have pcv : v.rip = addr p.entry 518 := by
      change addr p.entry (if u.flags.zf then 518 else 515) = _
      simp [show u.flags.zf = true by simpa using z.trans ack]
    simp only [Bool.false_eq_true,if_false,List.append_nil]
    refine ⟨v,?_,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pcv,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,
    h.tail,
    h.time,
    h.addr,
    h.count,
    h.barrier⟩⟩
    simpa only [observe,h.addr] using path
  | true =>
    have pcv : v.rip = addr p.entry 515 := by
      change addr p.entry (if u.flags.zf then 518 else 515) = _
      simp [show u.flags.zf = false by simpa using z.trans ack]
    let t : Cpu := {v with regs := {v.regs with rdx := v.regs.r11},rip := addr p.entry 518}
    have move :=
      scalarStep (s := v) 515 (by decide) image pcv h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 515 ≠ 708) h)) (.stop t)
    simp only [if_true]
    refine ⟨t,?_,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,
    h.tail,
    h.time,
    h.addr,
    h.count,
    stamp⟩⟩
    simpa only [observe,h.addr,List.cons_append,List.nil_append] using path.append move

end Quic.DetectLoss.Machine.X86_64

import Proofs.QuicRecordGoneDebit
import Proofs.QuicRecordGoneX86Flags
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def due (a : Invocation os) := flightBytes (arena a a.initial) (req a)
def sent (a : Invocation os) := packetBytes (arena a a.initial) (req a)
def remaining (a : Invocation os) := subtract (due a) (sent a)

theorem flightField (a : Invocation os) :
    Field (buffers a) (connection a + 2224) (flightOffset (req a)) :=
  a.input.connField 2224 (by decide) (by decide)

theorem debit_read (e : Loaded l a)
    (h : View (buffers a) (arena a s) (cleared (arena a a.initial) (req a))) :
    s.mem.readSize .q (connection a + 2224) = due a :=
  (prior_word h e (flightField a)).trans (prior_flight a.input.valid)

def debitTrace (p : Buffers) (c : Address) (enough : Bool) : List Event :=
  [⟨addr p.entry 60,4,[]⟩,⟨addr p.entry 64,7,[(.read,c+2224,8)]⟩,
    ⟨addr p.entry 71,3,[]⟩,⟨addr p.entry 74,2,[]⟩] ++
    (if enough then [] else [⟨addr p.entry 76,2,[]⟩]) ++
    [⟨addr p.entry 78,7,[(.write,c+2224,8)]⟩]

theorem debit_end (e : Loaded l a) (targets : Targets (buffers a))
    (h : Ledger a s 78 (cleared (arena a a.initial) (req a))) (value : s.regs.rcx = remaining a) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 78,7,[(.write,connection a+2224,8)]⟩] s t ∧
      Ledger a t 85 (debited (arena a a.initial) (req a)) := by
  let p := buffers a
  let t := scalar p.entry s 78
  have last := scalarStep (s := s) 78 (by decide) (h.image e) h.pc h.running (canonical_code e)
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 78 ≠ 262) h)) (.stop t)
  have mem : t.mem = s.mem.writeSize .q (connection a + 2224) (remaining a) := by
    change s.mem.writeSize .q (s.regs.rbx + 2224) s.regs.rcx = _
    rw [h.connPtr,value]
  have done := h.toControl.store e h.view (flightField a) _ mem h.running h.sp h.fixed
  exact ⟨t,by simpa only [observe,h.connPtr] using last,
    done.1,rfl,h.base,h.recPtr,h.connPtr,h.ack,h.detail,done.2⟩

theorem debit_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : Ledger a s 60 (cleared (arena a a.initial) (req a))) :
    ∃ t, Steps (buffers a).entry
      (debitTrace (buffers a) (connection a) (decide (sent a ≤ due a))) s t ∧
      Ledger a t 85 (debited (arena a a.initial) (req a)) := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 60
  let v := scalar p.entry u 64
  let w := scalar p.entry v 71
  let y := scalar p.entry w 74
  have path := scalarStep (s := s) 60 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 60 ≠ 262) h))
    (scalarStep (s := u) 64 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 64 ≠ 262) h))
      (scalarStep (s := v) 71 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 71 ≠ 262) h))
        (scalarStep (s := w) 74 (by decide) image rfl h.running code
          targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 74 ≠ 262) h)) (.stop y))))
  have cu : u.regs.rbx = connection a := h.connPtr
  have x : v.regs.rcx = due a := by
    change s.mem.readSize .q (u.regs.rbx + 2224) = _
    rw [cu];exact debit_read e h.view
  have z : v.regs.rax = sent a := by
    change s.regs.r13 &&& 65535 = _
    rw [h.detail];rfl
  have keep : (!w.flags.cf) = decide (sent a ≤ due a) := by
    change (!(Flags.sub .q v.regs.rcx v.regs.rax v.flags).cf) = _
    rw [x,z]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q,BitVec.le_def]
  have cy : y.regs.rbx = connection a := h.connPtr
  have pc : y.rip = addr p.entry (if decide (sent a ≤ due a) then 78 else 76) := by
    change addr p.entry (if !w.flags.cf then 78 else 76) = _
    rw [keep]
  by_cases enough : sent a ≤ due a
  · rw [if_pos (decide_eq_true enough)] at pc
    have value : y.regs.rcx = remaining a := by
      change v.regs.rcx - v.regs.rax = _
      rw [x,z,remaining,subtract,if_pos enough]
    have ready : Ledger a y 78 (cleared (arena a a.initial) (req a)) :=
      ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.base,h.recPtr,cy,h.ack,h.detail,h.view⟩
    obtain ⟨t,last,done⟩ := debit_end e targets ready value
    refine ⟨t,?_,done⟩
    simpa only [debitTrace,observe,cu,enough,decide_true,↓reduceIte,
      List.cons_append,List.nil_append] using path.append last
  · rw [if_neg (by simp [enough])] at pc
    let q := scalar p.entry y 76
    have zero := scalarStep (s := y) 76 (by decide) image pc h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 76 ≠ 262) h)) (.stop q)
    have value : q.regs.rcx = remaining a := by
      rw [remaining,subtract,if_neg enough];rfl
    have ready : Ledger a q 78 (cleared (arena a a.initial) (req a)) :=
      ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.recPtr,cy,h.ack,h.detail,h.view⟩
    obtain ⟨t,last,done⟩ := debit_end e targets ready value
    refine ⟨t,?_,done⟩
    simpa only [debitTrace,observe,cu,enough,decide_false,Bool.false_eq_true,↓reduceIte,
      List.cons_append,List.nil_append] using path.append (zero.append last)

end Quic.RecordGone.X86_64
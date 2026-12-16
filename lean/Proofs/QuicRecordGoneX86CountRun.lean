import Proofs.QuicRecordGoneX86Counter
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


def countTrace (p : Buffers) (r : Address) (zero : Bool) : List Event :=
  [⟨addr p.entry 125,5,[(.read,frame p + 40,8)]⟩,⟨addr p.entry 130,4,[]⟩,
    ⟨addr p.entry 134,7,[(.read,r,8)]⟩,⟨addr p.entry 141,3,[]⟩,
    ⟨addr p.entry 144,2,[]⟩] ++
    (if zero then [] else [⟨addr p.entry 146,3,[]⟩]) ++
    [⟨addr p.entry 149,7,[(.write,r,8)]⟩]

theorem count_end (e : Loaded l a) (targets : Targets (buffers a))
    (h : Ledger a s 149 (afterFlight (arena a a.initial) (req a)))
    (ptr : s.regs.rax = spacePtr a) (value : s.regs.rcx = reduced a) :
    ∃ t, Steps (buffers a).entry [⟨addr (buffers a).entry 149,7,[(.write,spacePtr a+488,8)]⟩] s t ∧
      Ledger a t 156 (counted a) := by
  let p := buffers a
  let t := scalar p.entry s 149
  have last := scalarStep (s := s) 149 (by decide) (h.image e) h.pc h.running (canonical_code e)
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 149 ≠ 262) h)) (.stop t)
  have mem : t.mem = s.mem.writeSize .q (spacePtr a + 488) (reduced a) := by
    change s.mem.writeSize .q (s.regs.rax + 488) s.regs.rcx = _
    rw [ptr,value]
  have done := h.toControl.store e h.view (countField a) _ mem h.running h.sp h.fixed
  exact ⟨t,by simpa only [observe,ptr] using last,
    done.1,rfl,h.base,h.recPtr,h.connPtr,h.ack,h.detail,done.2⟩

theorem count_run (e : Loaded l a) (targets : Targets (buffers a)) (h : SpaceFound a s) :
    ∃ t, Steps (buffers a).entry
      (countTrace (buffers a) (countPtr a) (decide (pending a = 0))) s t ∧
      Ledger a t 156 (counted a) := by
  let p := buffers a
  have image := h.image e
  have code := canonical_code e
  let u := scalar p.entry s 125
  let v := scalar p.entry u 130
  let w := scalar p.entry v 134
  let y := scalar p.entry w 141
  let z := scalar p.entry y 144
  have path := scalarStep (s := s) 125 (by decide) image h.pc h.running code
    targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 125 ≠ 262) h))
    (scalarStep (s := u) 130 (by decide) image rfl h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 130 ≠ 262) h))
      (scalarStep (s := v) 134 (by decide) image rfl h.running code
        targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 134 ≠ 262) h))
        (scalarStep (s := w) 141 (by decide) image rfl h.running code
          targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 141 ≠ 262) h))
          (scalarStep (s := y) 144 (by decide) image rfl h.running code
            targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 144 ≠ 262) h)) (.stop z)))))
  have ptr : v.regs.rax = spacePtr a := by
    change s.regs.rbx + s.mem.readSize .q (s.regs.rsp+40) = _
    rw [h.sp,h.connPtr,show s.mem.readSize .q (frame p + 40) = spaceWord a from h.result];rfl
  have val : w.regs.rcx = pending a := by
    change s.mem.readSize .q (v.regs.rax + 488) = _
    rw [ptr];exact count_read e h
  have keep : y.flags.zf = decide (pending a = 0) := by
    change (Flags.logic .q w.regs.rcx w.undefBit.1 w.flags).zf = _
    rw [val]
    apply Bool.eq_iff_iff.mpr
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q]
  have pc : z.rip = addr p.entry (if decide (pending a = 0) then 149 else 146) := by
    change addr p.entry (if y.flags.zf then 149 else 146) = _
    rw [keep]
  by_cases zero : pending a = 0
  · rw [if_pos (decide_eq_true zero)] at pc
    have value : z.regs.rcx = reduced a := by
      rw [reduced_eq,if_pos zero];exact val.trans zero
    have ready : Ledger a z 149 (afterFlight (arena a a.initial) (req a)) :=
      ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,pc,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
    obtain ⟨t,last,done⟩ := count_end e targets ready ptr value
    refine ⟨t,?_,done⟩
    simpa only [countTrace,countPtr,observe,h.sp,ptr,zero,decide_true,↓reduceIte,
      List.cons_append,List.nil_append] using path.append last
  · rw [if_neg (fun h => zero (of_decide_eq_true h))] at pc
    let q := scalar p.entry z 146
    have dec := scalarStep (s := z) 146 (by decide) image pc h.running code
      targets.space targets.ack targets.loss (fun h => False.elim ((by decide : 146 ≠ 262) h)) (.stop q)
    have value : q.regs.rcx = reduced a := by
      rw [reduced_eq,if_neg zero];exact congrArg (fun w => w-1) val
    have ready : Ledger a q 149 (afterFlight (arena a a.initial) (req a)) :=
      ⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.recPtr,h.connPtr,h.ack,h.detail,h.view⟩
    obtain ⟨t,last,done⟩ := count_end e targets ready ptr value
    refine ⟨t,?_,done⟩
    simpa only [countTrace,countPtr,observe,h.sp,ptr,zero,decide_false,Bool.false_eq_true,↓reduceIte,
      List.cons_append,List.nil_append] using path.append (dec.append last)

end Quic.RecordGone.X86_64
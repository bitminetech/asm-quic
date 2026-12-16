import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceRISCV64CountTrace
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : RAMMachine} {m : Bytes} {i : Nat}


theorem rawPath (e : Loaded l a) {es : List Event}
    (run : Tracked l.actualEntry a.callee.actualEntry es s t) :
    Tracked (buffers a).entry (buffers a).heapEntry es s t := by
  rw [buffer_entry e]
  exact run

theorem testCount (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 14) (scratch : Scratch s) (view : View (buffers a) (arena a s) m) :
    ∃ t, Segment a d (countTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if RangesRemove.count m (ranges (streamKey a)) = 0 then 68 else 24) ∧
      Control a t ∧ Scratch t ∧ bytes a t = bytes a s ∧
      HasWord t 5 (streamAddress (buffers a) (streamKey a)) := by
  let p := buffers a
  let k := streamKey a
  let n := RangesRemove.count m (ranges k)
  have count := countRead e view
  have safe := countTraceSafe e.geometry (tableFit a)
  have start : At (a := a) l s 14 := by
    refine ⟨?_,ctl.call⟩
    rw [← buffer_entry e];exact pc
  let mem0 := bytes a s
  have mStart : bytes a s = mem0 := rfl
  have sp := ctl.sp
  obtain ⟨s14,run14,pc14,m14,av14,w14_2,w14_5⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 14 [(.read,slot p 8,8)]] s u ∧
        At (a := a) l u 16 ∧ bytes a u = mem0 ∧ Scratch u ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) := by
    have step := one_load8 (src := 2) (dst := 5) e start (by decide) (by decide) (by decide) (frame p) sp 8 (by rfl)
      (slot p 8) (by rfl) (stackScope e 8 (by decide) (by decide)).1
    have obs : observe (address l.actualEntry 14) 14 s = event p 14 [(.read,slot p 8,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s.regs.get? .x2 = some (frame p) := sp
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 14 s 5 (mappedBytes (mapping a s) (slot p 8) 8)) (t := s) rfl).trans mStart
    have fresh := word_set (s := s) (n := 5) (base := l.actualEntry) (off := 14) (by decide) (mappedBytes (mapping a s) (slot p 8) 8)
    have eq : mappedBytes (mapping a s) (slot p 8) 8 = ptr p (streamOf a) := by
      rw [mappedWord (stackFit e.geometry (d := 8) (by decide)).2.2 mStart]
      exact ctl.saved.stream
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,scratch.regStep,regStep_keeps sp (by decide) (by decide) (by decide),
      result⟩
  let data := (mappedBytes (mapping a s14) (listAddress a) 1).zeroExtend 64
  let s16 := regStep l.actualEntry 16 s14 6 data
  have step16 := one_count e pc14 w14_5
  have pc16 : At (a := a) l s16 20 := step16.2
  have m16 : bytes a s16 = bytes a s :=
    (bytes_mem_congr (a := a) (s := s16) (t := s14) rfl).trans m14
  have run16 : Tracked l.actualEntry a.callee.actualEntry
      [event p 16 [(.read,streamAddress p k + 200,1)]] s14 s16 := by
    have word : s14.regs.get? .x5 = some (ptr p (streamOf a)) := w14_5
    have obs : observe (address l.actualEntry 16) 16 s14 =
        event p 16 [(.read,streamAddress p k + 200,1)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      simp only [observe,reg,word,Option.getD_some];rfl
    rw [← obs];exact step16.1
  have w16_2 : HasWord s16 2 (frame p) := regStep_keeps w14_2 (by decide) (by decide) (by decide)
  have w16_5 : HasWord s16 5 (streamAddress p k) := regStep_keeps w14_5 (by decide) (by decide) (by decide)
  have w16_6 : HasWord s16 6 data := word_set (by decide) data
  have av16 : Scratch s16 := av14.regStep
  have same : data.toNat = n := by
    have v14 : View (buffers a) (arena a s14) m := by
      unfold arena; rw [m14];exact view
    unfold data
    rw [BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    exact countRead e v14
  have z : data = 0 ↔ n = 0 := by rw [BitVec.toNat_eq,same];rfl
  have step := one_branch (lhs := 6) (rhs := 0) (target := 68) e pc16 (by decide)
    .eq 48 data 0 (by decide) (by decide) w16_6 (by rfl) (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 20) 20 s16 = event p 20 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,obs,z] at step
  have finish {u : RAMMachine} (pcu : At (a := a) l u (if n = 0 then 68 else 24))
      (spu : HasWord u 2 (frame p)) (mem : bytes a u = bytes a s) :
      Located a u (if n = 0 then 68 else 24) ∧ Control a u :=
    ⟨by unfold Located; rw [buffer_entry e];exact pcu.pc,
      pcu.frame,spu,by rw [mem]; exact ctl.memory,by rw [mem]; exact ctl.saved⟩
  by_cases empty : n = 0
  · rw [if_pos empty,if_pos empty] at step
    let u := jumpStep l.actualEntry 20 s16 (address l.actualEntry 68)
    have last := (bytes_mem_congr (a := a) (s := u) (t := s16) rfl).trans m16
    have atEnd : At (a := a) l u (if n = 0 then 68 else 24) := by rw [if_pos empty];exact step.2
    have done := finish atEnd (jump_keeps w16_2 (by decide) (by decide)) last
    have run := steps_append run14 (steps_append run16 step.1)
    have real := rawPath e run
    exact ⟨u,Segment.straight real safe,done.1,done.2,av16.jumpStep,last,
      jump_keeps w16_5 (by decide) (by decide)⟩
  · rw [if_neg empty,if_neg empty] at step
    let u := skipStep l.actualEntry 20 s16
    have last := (bytes_mem_congr (a := a) (s := u) (t := s16) rfl).trans m16
    have atEnd : At (a := a) l u (if n = 0 then 68 else 24) := by rw [if_neg empty];exact step.2
    have done := finish atEnd (skip_keeps w16_2 (by decide) (by decide)) last
    have run := steps_append run14 (steps_append run16 step.1)
    have real := rawPath e run
    exact ⟨u,Segment.straight real safe,done.1,done.2,av16.skipStep,last,
      skip_keeps w16_5 (by decide) (by decide)⟩

end Quic.StreamAdvance.RISCV64

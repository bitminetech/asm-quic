import Proofs.QuicStreamAdvanceRISCV64Absorb

noncomputable section
namespace Quic.StreamAdvance.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


theorem headPlus (p : Buffers) (stream : Nat) :
    ptr p stream + 72 = headAddress p stream := by
  simp only [headAddress,ptr,StreamAdvance.headField,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

def testTrace (p : Buffers) (stream : Nat) : List Event :=
  [event p 68 [(.read,slot p 8,8)],event p 70 [(.read,headAddress p stream,8)],event p 74]

theorem test_head (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 68)
    (off : Address) (head : wordAt (bytes a s) (headAddress (buffers a) (streamOf a)) = off) :
    let p := buffers a
    ∃ t, Tracked l.actualEntry a.callee.actualEntry (testTrace p (streamOf a)) s t ∧
      At (a := a) l t (if off = 0 then 132 else 78) ∧ Control a t ∧ bytes a t = bytes a s ∧
      HasWord t 5 (ptr p (streamOf a)) ∧ HasWord t 6 off := by
  let p := buffers a
  let m := bytes a s
  have mStart : bytes a s = m := rfl
  have sp := ctl.sp
  obtain ⟨s14,run14,pc14,m14,w14_2,w14_5⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 68 [(.read,slot p 8,8)]] s u ∧
        At (a := a) l u 70 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) := by
    have step := one_load8 (src := 2) (dst := 5) e pc (by decide) (by decide) (by decide) (frame p) sp 8 (by rfl)
      (slot p 8) (by rfl) (stackScope e 8 (by decide) (by decide)).1
    have obs : observe (address l.actualEntry 68) 68 s = event p 68 [(.read,slot p 8,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s.regs.get? .x2 = some (frame p) := sp
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 68 s 5 (mappedBytes (mapping a s) (slot p 8) 8)) (t := s) rfl).trans mStart
    have fresh := word_set (s := s) (n := 5) (base := l.actualEntry) (off := 68) (by decide) (mappedBytes (mapping a s) (slot p 8) 8)
    have eq : mappedBytes (mapping a s) (slot p 8) 8 = ptr p (streamOf a) := by
      rw [mappedWord (stackFit e.geometry (d := 8) (by decide)).2.2 mStart]
      exact ctl.saved.stream
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps sp (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s16,run16,pc16,m16,w16_2,w16_5,w16_6⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 70 [(.read,headAddress p (streamOf a),8)]] s14 u ∧
        At (a := a) l u 74 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) ∧
        HasWord u 6 (off) := by
    have step := one_load8 (src := 5) (dst := 6) e pc14 (by decide) (by decide) (by decide) (ptr p (streamOf a)) w14_5 72 (by rfl)
      (headAddress p (streamOf a)) (by exact headPlus _ _) (headScope a e.geometry).1
    have obs : observe (address l.actualEntry 70) 70 s14 = event p 70 [(.read,headAddress p (streamOf a),8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s14.regs.get? .x5 = some (ptr p (streamOf a)) := w14_5
      simp only [observe,reg,word,Option.getD_some]
      rw [headPlus]
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 70 s14 6 (mappedBytes (mapping a s14) (headAddress p (streamOf a)) 8)) (t := s14) rfl).trans m14
    have fresh := word_set (s := s14) (n := 6) (base := l.actualEntry) (off := 70) (by decide) (mappedBytes (mapping a s14) (headAddress p (streamOf a)) 8)
    have eq : mappedBytes (mapping a s14) (headAddress p (streamOf a)) 8 = off := by
      rw [mappedWord (show (headAddress p (streamOf a)).toNat+8 ≤ 2^64 from (stateFit e.geometry (streamHeadFits a)).2.2) m14]
      exact head
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w14_2 (by decide) (by decide) (by decide),
      regStep_keeps w14_5 (by decide) (by decide) (by decide),
      result⟩

  have step := one_branch (lhs := 6) (rhs := 0) (target := 132) e pc16 (by decide)
    .eq 58 off 0 (by decide) (by decide) w16_6 (by rfl) (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 74) 74 s16 = event p 74 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  have finish {u : RAMMachine} (pcu : At (a := a) l u (if off = 0 then 132 else 78))
      (spu : HasWord u 2 (frame p)) (mem : bytes a u = m) : Control a u :=
    ⟨pcu.frame,spu,by rw [mem]; exact ctl.memory,by rw [mem]; exact ctl.saved⟩
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,obs] at step
  by_cases z : off = 0
  · rw [if_pos z,if_pos z] at step
    have pc' : At (a := a) l (jumpStep l.actualEntry 74 s16 (address l.actualEntry 132))
        (if off = 0 then 132 else 78) := by rw [if_pos z]; exact step.2
    have last := (bytes_mem_congr (a := a) (s := jumpStep l.actualEntry 74 s16 (address l.actualEntry 132)) (t := s16) rfl).trans m16
    exact ⟨_,steps_append run14 (steps_append run16 step.1),pc',
      finish pc' (jump_keeps w16_2 (by decide) (by decide)) last,last,
      jump_keeps w16_5 (by decide) (by decide),jump_keeps w16_6 (by decide) (by decide)⟩
  · rw [if_neg z,if_neg z] at step
    have pc' : At (a := a) l (skipStep l.actualEntry 74 s16)
        (if off = 0 then 132 else 78) := by rw [if_neg z]; exact step.2
    have last := (bytes_mem_congr (a := a) (s := skipStep l.actualEntry 74 s16) (t := s16) rfl).trans m16
    exact ⟨_,steps_append run14 (steps_append run16 step.1),pc',
      finish pc' (skip_keeps w16_2 (by decide) (by decide)) last,last,
      skip_keeps w16_5 (by decide) (by decide),skip_keeps w16_6 (by decide) (by decide)⟩

end Quic.StreamAdvance.RISCV64

import Proofs.QuicStreamDropRISCV64Prologue

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}


theorem headPlus (p : Buffers) (stream : Nat) :
    ptr p stream + 72 = headAddress p stream := by
  simp only [headAddress,ptr,StreamDrop.headField,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

def testTrace (p : Buffers) (stream : Nat) : List Event :=
  [event p 14 [(.read,slot p 8,8)],event p 16 [(.read,headAddress p stream,8)],event p 20]

theorem test_head (e : Loaded l a) (ctl : Control a s) (pc : At (a := a) l s 14)
    (off : Address) (head : wordAt (bytes a s) (headAddress (buffers a) (streamOf a)) = off) :
    let p := buffers a
    ∃ t, Steps l.actualEntry a.callee.actualEntry (testTrace p (streamOf a)) s t ∧
      At (a := a) l t (if off = 0 then 48 else 24) ∧ Control a t ∧ bytes a t = bytes a s ∧
      HasWord t 5 (ptr p (streamOf a)) ∧ HasWord t 6 off := by
  let p := buffers a
  let m := bytes a s
  have mStart : bytes a s = m := rfl
  have sp := ctl.sp
  obtain ⟨s14,run14,pc14,m14,w14_2,w14_5⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 14 [(.read,slot p 8,8)]] s u ∧
        At (a := a) l u 16 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) := by
    have step := one_load8 (src := 2) (dst := 5) e pc (by decide) (by decide) (by decide) (frame p) sp 8 (by rfl)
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
    exact ⟨_,run,pc,mem,regStep_keeps sp (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s16,run16,pc16,m16,w16_2,w16_5,w16_6⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 16 [(.read,headAddress p (streamOf a),8)]] s14 u ∧
        At (a := a) l u 20 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 5 (ptr p (streamOf a)) ∧
        HasWord u 6 (off) := by
    have step := one_load8 (src := 5) (dst := 6) e pc14 (by decide) (by decide) (by decide) (ptr p (streamOf a)) w14_5 72 (by rfl)
      (headAddress p (streamOf a)) (by exact headPlus _ _) (headScope a e.geometry).1
    have obs : observe (address l.actualEntry 16) 16 s14 = event p 16 [(.read,headAddress p (streamOf a),8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s14.regs.get? .x5 = some (ptr p (streamOf a)) := w14_5
      simp only [observe,reg,word,Option.getD_some]
      rw [headPlus]
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 16 s14 6 (mappedBytes (mapping a s14) (headAddress p (streamOf a)) 8)) (t := s14) rfl).trans m14
    have fresh := word_set (s := s14) (n := 6) (base := l.actualEntry) (off := 16) (by decide) (mappedBytes (mapping a s14) (headAddress p (streamOf a)) 8)
    have eq : mappedBytes (mapping a s14) (headAddress p (streamOf a)) 8 = off := by
      rw [mappedWord (show (headAddress p (streamOf a)).toNat+8 ≤ 2^64 from (stateFit e.geometry (streamHeadFits a)).2.2) m14]
      exact head
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w14_2 (by decide) (by decide) (by decide),
      regStep_keeps w14_5 (by decide) (by decide) (by decide),
      result⟩

  have step := one_branch (lhs := 6) (rhs := 0) (target := 48) e pc16 (by decide)
    .eq 28 off 0 (by decide) (by decide) w16_6 (by rfl) (by rfl)
    (pc_relative _ _ (by decide +kernel)) (by decide)
  have obs : observe (address l.actualEntry 20) 20 s16 = event p 20 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  have finish {u : RAMMachine} (pcu : At (a := a) l u (if off = 0 then 48 else 24))
      (spu : HasWord u 2 (frame p)) (mem : bytes a u = m) : Control a u :=
    ⟨pcu.frame,spu,by rw [mem]; exact ctl.memory,by rw [mem]; exact ctl.saved⟩
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,obs] at step
  by_cases z : off = 0
  · rw [if_pos z,if_pos z] at step
    have pc' : At (a := a) l (jumpStep l.actualEntry 20 s16 (address l.actualEntry 48))
        (if off = 0 then 48 else 24) := by rw [if_pos z]; exact step.2
    have last := (bytes_mem_congr (a := a) (s := jumpStep l.actualEntry 20 s16 (address l.actualEntry 48)) (t := s16) rfl).trans m16
    exact ⟨_,steps_append run14 (steps_append run16 step.1),pc',
      finish pc' (jump_keeps w16_2 (by decide) (by decide)) last,last,
      jump_keeps w16_5 (by decide) (by decide),jump_keeps w16_6 (by decide) (by decide)⟩
  · rw [if_neg z,if_neg z] at step
    have pc' : At (a := a) l (skipStep l.actualEntry 20 s16)
        (if off = 0 then 48 else 24) := by rw [if_neg z]; exact step.2
    have last := (bytes_mem_congr (a := a) (s := skipStep l.actualEntry 20 s16) (t := s16) rfl).trans m16
    exact ⟨_,steps_append run14 (steps_append run16 step.1),pc',
      finish pc' (skip_keeps w16_2 (by decide) (by decide)) last,last,
      skip_keeps w16_5 (by decide) (by decide),skip_keeps w16_6 (by decide) (by decide)⟩

def returnTrace (p : Buffers) : List Event :=
  [event p 82,event p 84 [(.read,slot p 24,8)],event p 86,event p 88]

theorem return_zero (e : Loaded l a) (sp : HasWord s 2 (frame (buffers a)))
    (link : wordAt (bytes a s) (slot (buffers a) 24) = (buffers a).ret) (pc : At (a := a) l s 82) :
    ∃ t, Steps l.actualEntry a.callee.actualEntry (returnTrace (buffers a)) s t ∧
      t.regs.get? .PC = some (continuation l) ∧ bytes a t = bytes a s ∧
      reg t .x10 = 0 ∧ t.regs.get? .x10 = some 0 ∧ ResidentFrame a.footprint a.initial t := by
  let p := buffers a
  let m := bytes a s
  have mStart : bytes a s = m := rfl
  obtain ⟨s48,run48,pc48,m48,w48_2,w48_10⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 82] s u ∧
        At (a := a) l u 84 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (0) := by
    have step := one_addi (src := 0) (dst := 10) e pc (by decide) (by decide) (by decide) (0 : Address) (by rfl) (0) (by rfl)
    have obs : observe (address l.actualEntry 82) 82 s = event p 82 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 82 s 10 ((0 : Address) + sign_extend (m := 64) (0 : BitVec 12))) (t := s) rfl).trans mStart
    have fresh := word_set (s := s) (n := 10) (base := l.actualEntry) (off := 82) (by decide) ((0 : Address) + sign_extend (m := 64) (0 : BitVec 12))
    have eq : (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 := by rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps sp (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s50,run50,pc50,m50,w50_2,w50_10,w50_1⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 84 [(.read,slot p 24,8)]] s48 u ∧
        At (a := a) l u 86 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (0) ∧
        HasWord u 1 (continuation l) := by
    have step := one_load8 (src := 2) (dst := 1) e pc48 (by decide) (by decide) (by decide) (frame p) w48_2 24 (by rfl)
      (slot p 24) (by rfl) (stackScope e 24 (by decide) (by decide)).1
    have obs : observe (address l.actualEntry 84) 84 s48 = event p 84 [(.read,slot p 24,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s48.regs.get? .x2 = some (frame p) := w48_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 84 s48 1 (mappedBytes (mapping a s48) (slot p 24) 8)) (t := s48) rfl).trans m48
    have fresh := word_set (s := s48) (n := 1) (base := l.actualEntry) (off := 84) (by decide) (mappedBytes (mapping a s48) (slot p 24) 8)
    have eq : mappedBytes (mapping a s48) (slot p 24) 8 = continuation l := by
      rw [mappedWord (stackFit e.geometry (d := 24) (by decide)).2.2 m48]
      exact link.trans (buffer_return e)
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w48_2 (by decide) (by decide) (by decide),
      regStep_keeps w48_10 (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s52,run52,pc52,m52,w52_2,w52_10,w52_1⟩ :
      ∃ u, Steps l.actualEntry a.callee.actualEntry [event p 86] s50 u ∧
        At (a := a) l u 88 ∧ bytes a u = m ∧
        HasWord u 2 (p.sp) ∧
        HasWord u 10 (0) ∧
        HasWord u 1 (continuation l) := by
    have step := one_addi (src := 2) (dst := 2) e pc50 (by decide) (by decide) (by decide) (frame p) w50_2 (32) (by rfl)
    have obs : observe (address l.actualEntry 86) 86 s50 = event p 86 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 86 s50 2 ((frame p) + sign_extend (m := 64) (32 : BitVec 12))) (t := s50) rfl).trans m50
    have fresh := word_set (s := s50) (n := 2) (base := l.actualEntry) (off := 86) (by decide) ((frame p) + sign_extend (m := 64) (32 : BitVec 12))
    have eq : (frame p) + sign_extend (m := 64) (32 : BitVec 12) = p.sp := by change p.sp - 32 + 32 = p.sp; bv_omega
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,result,
      regStep_keeps w50_10 (by decide) (by decide) (by decide),
      regStep_keeps w50_1 (by decide) (by decide) (by decide)⟩

  obtain ⟨run54,ret,fr⟩ := one_return e pc52 (by decide) w52_1 (by rfl)
  have obs : observe (address l.actualEntry 88) 88 s52 = event p 88 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  rw [obs] at run54
  let u := jumpStep l.actualEntry 88 s52 (continuation l)
  have link : u.regs.get? .x1 = some (continuation l) := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 88) w52_1 (by decide) (by decide)
  have stack : u.regs.get? .x2 = some p.sp := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 88) w52_2 (by decide) (by decide)
  have status : u.regs.get? .x10 = some 0 := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 88) w52_10 (by decide) (by decide)
  refine ⟨u,steps_append run48 (steps_append run50 (steps_append run52 run54)),ret,
    (bytes_mem_congr (s := u) (t := s52) rfl).trans m52,?_,status,
    fr.protected (link.trans e.returning.symm)
      (stack.trans (mapReg a.initial .x2 (e.registers _ (by simp))).symm)⟩
  simp [reg,status]

end Quic.StreamDrop.RISCV64

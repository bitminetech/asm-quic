import Proofs.QuicStreamAdvanceRISCV64Finish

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


def returnTrace (p : Buffers) : List Event :=
  [event p 164,event p 166 [(.read,slot p 40,8)],event p 168,event p 170]

theorem return_zero (e : Loaded l a) (sp : HasWord s 2 (frame (buffers a)))
    (link : wordAt (bytes a s) (slot (buffers a) 40) = (buffers a).ret) (pc : At (a := a) l s 164) :
    ∃ t, Tracked l.actualEntry a.callee.actualEntry (returnTrace (buffers a)) s t ∧
      t.regs.get? .PC = some (continuation l) ∧ bytes a t = bytes a s ∧
      reg t .x10 = 0 ∧ ResidentFrame a.footprint a.initial t := by
  let p := buffers a
  let m := bytes a s
  have mStart : bytes a s = m := rfl
  obtain ⟨s48,run48,pc48,m48,w48_2,w48_10⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 164] s u ∧
        At (a := a) l u 166 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (0) := by
    have step := one_addi (src := 0) (dst := 10) e pc (by decide) (by decide) (by decide) (0 : Address) (by rfl) (0) (by rfl)
    have obs : observe (address l.actualEntry 164) 164 s = event p 164 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 164 s 10 ((0 : Address) + sign_extend (m := 64) (0 : BitVec 12))) (t := s) rfl).trans mStart
    have fresh := word_set (s := s) (n := 10) (base := l.actualEntry) (off := 164) (by decide) ((0 : Address) + sign_extend (m := 64) (0 : BitVec 12))
    have eq : (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 := by rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps sp (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s50,run50,pc50,m50,w50_2,w50_10,w50_1⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 166 [(.read,slot p 40,8)]] s48 u ∧
        At (a := a) l u 168 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (0) ∧
        HasWord u 1 (continuation l) := by
    have step := one_load8 (src := 2) (dst := 1) e pc48 (by decide) (by decide) (by decide) (frame p) w48_2 40 (by rfl)
      (slot p 40) (by rfl) (stackScope e 40 (by decide) (by decide)).1
    have obs : observe (address l.actualEntry 166) 166 s48 = event p 166 [(.read,slot p 40,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      have word : s48.regs.get? .x2 = some (frame p) := w48_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 166 s48 1 (mappedBytes (mapping a s48) (slot p 40) 8)) (t := s48) rfl).trans m48
    have fresh := word_set (s := s48) (n := 1) (base := l.actualEntry) (off := 166) (by decide) (mappedBytes (mapping a s48) (slot p 40) 8)
    have eq : mappedBytes (mapping a s48) (slot p 40) 8 = continuation l := by
      rw [mappedWord (stackFit e.geometry (d := 40) (by decide)).2.2 m48]
      exact link.trans (buffer_return e)
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w48_2 (by decide) (by decide) (by decide),
      regStep_keeps w48_10 (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s52,run52,pc52,m52,w52_2,w52_10,w52_1⟩ :
      ∃ u, Tracked l.actualEntry a.callee.actualEntry [event p 168] s50 u ∧
        At (a := a) l u 170 ∧ bytes a u = m ∧
        HasWord u 2 (p.sp) ∧
        HasWord u 10 (0) ∧
        HasWord u 1 (continuation l) := by
    have step := one_addi (src := 2) (dst := 2) e pc50 (by decide) (by decide) (by decide) (frame p) w50_2 (48) (by rfl)
    have obs : observe (address l.actualEntry 168) 168 s50 = event p 168 := by
      unfold event
      rw [show p.entry = l.actualEntry from buffer_entry e]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 168 s50 2 ((frame p) + sign_extend (m := 64) (48 : BitVec 12))) (t := s50) rfl).trans m50
    have fresh := word_set (s := s50) (n := 2) (base := l.actualEntry) (off := 168) (by decide) ((frame p) + sign_extend (m := 64) (48 : BitVec 12))
    have eq : (frame p) + sign_extend (m := 64) (48 : BitVec 12) = p.sp := by change p.sp - 48 + 48 = p.sp; bv_omega
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,result,
      regStep_keeps w50_10 (by decide) (by decide) (by decide),
      regStep_keeps w50_1 (by decide) (by decide) (by decide)⟩

  obtain ⟨run54,ret,fr⟩ := one_return e pc52 (by decide) w52_1 (by rfl)
  have obs : observe (address l.actualEntry 170) 170 s52 = event p 170 := by
    unfold event; rw [show p.entry = _ from buffer_entry e]; rfl
  rw [obs] at run54
  let u := jumpStep l.actualEntry 170 s52 (continuation l)
  have link : u.regs.get? .x1 = some (continuation l) := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 170) w52_1 (by decide) (by decide)
  have stack : u.regs.get? .x2 = some p.sp := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 170) w52_2 (by decide) (by decide)
  have status : u.regs.get? .x10 = some 0 := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 170) w52_10 (by decide) (by decide)
  refine ⟨u,steps_append run48 (steps_append run50 (steps_append run52 run54)),ret,
    (bytes_mem_congr (s := u) (t := s52) rfl).trans m52,?_,
    fr.protected (link.trans e.returning.symm)
      (stack.trans (mapReg a.initial .x2 (e.registers _ (by simp))).symm)⟩
  simp [reg,status]

end Quic.StreamAdvance.RISCV64

import Proofs.QuicStreamResetLocalRISCV64Unique
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalRISCV64Entry

noncomputable section

namespace Quic.StreamResetLocal.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {p : Buffers}

def returnTrace (p : Buffers) : List Event :=
  [event p 64,event p 66 [(.read,slot p 8,8)],event p 68,event p 70]

theorem return_zero (e : Loaded l a) (sp : HasWord s 2 (frame (buffers a)))
    (link : wordAt (bytes a s) (slot (buffers a) 8) = (buffers a).ret) (pc : At (a := a) l s 64) :
    ∃ t, Steps l.actualEntry (returnTrace (buffers a)) s t ∧
      t.regs.get? .PC = some (continuation l) ∧ bytes a t = bytes a s ∧
      reg t .x10 = 0 ∧ t.regs.get? .x10 = some 0 ∧ Stable a.footprint a.initial t := by
  let p := buffers a
  let m := bytes a s
  have mStart : bytes a s = m := rfl
  obtain ⟨s48,run48,pc48,m48,w48_2,w48_10⟩ :
      ∃ u, Steps l.actualEntry [event p 64] s u ∧
        At (a := a) l u 66 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (0) := by
    have step := one_addi (src := 0) (dst := 10) e pc (by decide) (by decide) (by decide) (0 : Address) (by rfl) (0) (by rfl)
    have obs : observe (address l.actualEntry 64) 64 s = event p 64 := by
      unfold event
      rw [show p.entry = l.actualEntry from e.link.parent]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 64 s 10 ((0 : Address) + sign_extend (m := 64) (0 : BitVec 12))) (t := s) rfl).trans mStart
    have fresh := word_set (s := s) (n := 10) (base := l.actualEntry) (off := 64) (by decide) ((0 : Address) + sign_extend (m := 64) (0 : BitVec 12))
    have eq : (0 : Address) + sign_extend (m := 64) (0 : BitVec 12) = 0 := by rfl
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps sp (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s50,run50,pc50,m50,w50_2,w50_10,w50_1⟩ :
      ∃ u, Steps l.actualEntry [event p 66 [(.read,slot p 8,8)]] s48 u ∧
        At (a := a) l u 68 ∧ bytes a u = m ∧
        HasWord u 2 (frame p) ∧
        HasWord u 10 (0) ∧
        HasWord u 1 (continuation l) := by
    have step := one_load8 (src := 2) (dst := 1) e pc48 (by decide) (by decide) (by decide) (frame p) w48_2 8 (by rfl)
      (slot p 8) (by rfl) (stackScope e 8 (by decide) (by decide)).1
    have obs : observe (address l.actualEntry 66) 66 s48 = event p 66 [(.read,slot p 8,8)] := by
      unfold event
      rw [show p.entry = l.actualEntry from e.link.parent]
      have word : s48.regs.get? .x2 = some (frame p) := w48_2
      simp only [observe,reg,word,Option.getD_some]
      try rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 66 s48 1 (mappedBytes (mapping a s48) (slot p 8) 8)) (t := s48) rfl).trans m48
    have fresh := word_set (s := s48) (n := 1) (base := l.actualEntry) (off := 66) (by decide) (mappedBytes (mapping a s48) (slot p 8) 8)
    have eq : mappedBytes (mapping a s48) (slot p 8) 8 = continuation l := by
      rw [mappedWord (stackFit e.geometry (d := 8) (by decide)).2.2 m48]
      exact link.trans (e.ret)
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,regStep_keeps w48_2 (by decide) (by decide) (by decide),
      regStep_keeps w48_10 (by decide) (by decide) (by decide),
      result⟩
  obtain ⟨s52,run52,pc52,m52,w52_2,w52_10,w52_1⟩ :
      ∃ u, Steps l.actualEntry [event p 68] s50 u ∧
        At (a := a) l u 70 ∧ bytes a u = m ∧
        HasWord u 2 (p.sp) ∧
        HasWord u 10 (0) ∧
        HasWord u 1 (continuation l) := by
    have step := one_addi (src := 2) (dst := 2) e pc50 (by decide) (by decide) (by decide) (frame p) w50_2 (16) (by rfl)
    have obs : observe (address l.actualEntry 68) 68 s50 = event p 68 := by
      unfold event
      rw [show p.entry = l.actualEntry from e.link.parent]
      rfl
    obtain ⟨run,pc⟩ := step
    rw [obs] at run
    have mem := (bytes_mem_congr (a := a) (s := regStep l.actualEntry 68 s50 2 ((frame p) + sign_extend (m := 64) (16 : BitVec 12))) (t := s50) rfl).trans m50
    have fresh := word_set (s := s50) (n := 2) (base := l.actualEntry) (off := 68) (by decide) ((frame p) + sign_extend (m := 64) (16 : BitVec 12))
    have eq : (frame p) + sign_extend (m := 64) (16 : BitVec 12) = p.sp := by change p.sp - 16 + 16 = p.sp; bv_omega
    have result := HasWord.revalue fresh eq
    exact ⟨_,run,pc,mem,result,
      regStep_keeps w50_10 (by decide) (by decide) (by decide),
      regStep_keeps w50_1 (by decide) (by decide) (by decide)⟩

  obtain ⟨run54,ret,fr⟩ := one_return e pc52 (by decide) w52_1 (by rfl)
  have obs : observe (address l.actualEntry 70) 70 s52 = event p 70 := by
    unfold event; rw [show p.entry = _ from e.link.parent]; rfl
  rw [obs] at run54
  let u := jumpStep l.actualEntry 70 s52 (continuation l)
  have link : u.regs.get? .x1 = some (continuation l) := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 70) w52_1 (by decide) (by decide)
  have stack : u.regs.get? .x2 = some p.sp := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 70) w52_2 (by decide) (by decide)
  have status : u.regs.get? .x10 = some 0 := jump_keeps (dest := continuation l)
    (base := l.actualEntry) (off := 70) w52_10 (by decide) (by decide)
  refine ⟨u,steps_append run48 (steps_append run50 (steps_append run52 run54)),ret,
    (bytes_mem_congr (s := u) (t := s52) rfl).trans m52,?_,status,
    fr.protected (link.trans e.returning.symm)
      (stack.trans e.sp.symm)⟩
  simp [reg,status]

end Quic.StreamResetLocal.RISCV64

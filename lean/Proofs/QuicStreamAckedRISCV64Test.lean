import Proofs.QuicStreamAckedRISCV64Logic
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def flags (a : Invocation) := readWord (arena a a.initial) ((input a).stream + 48)
def skipped (a : Invocation) := reset (arena a a.initial) (input a).stream

structure Tested (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry (if skipped a then 178 else 58))
  state : HasWord s 9 (buffers a).state
  ptr : HasWord s 8 (streamPtr a)
  start : HasWord s 19 (input a).start
  stop : HasWord s 20 (input a).incoming.stop
  fin : HasWord s 13 (input a).fin
  scratch : Scratch s
  flag : HasWord s 12 (flags a)

  stackOnly : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

open Quic.HeapFree.RISCV64 (Condition)

def testTrace (p : Buffers) (stream : Nat) : List Event :=
  [event p 44 [(.read,ptr p stream + 48,8)],event p 46,event p 48,event p 50,event p 52,event p 56]

theorem test_run (e : Loaded l a) (h : Fields a s) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a) (input a).stream) s t ∧ Tested a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have atSite : At (a := a) l s 44 := ⟨by rw [← base]; exact h.pc,h.fixed⟩
  obtain ⟨rd,_,fit⟩ := ram_scope e (d := 48) (by decide) (by decide)
  have read : mappedBytes (mapping a s) (streamPtr a + 48) 8 = flags a :=
    (mappedWord fit rfl).trans (field_word e (h.view e.geometry) 48 (by decide))
  have run44 := one_load8 (src := 8) (dst := 12) e atSite (by decide) (by decide) (by decide)
    _ h.ptr 48 rfl (streamPtr a + 48) rfl rd
  dsimp only at run44
  rw [read] at run44
  let s44 := regStep l.actualEntry 44 s 12 (flags a)
  have pc44 : At (a := a) l s44 46 := run44.2
  have w44 : HasWord s44 12 (flags a) := word_set (by decide) _
  have run46 := move_reg (src := 12) (dst := 14) e pc44 (by decide) (by decide) (by decide) _ w44 rfl
  let s46 := regStep l.actualEntry 46 s44 14 (flags a)
  have pc46 : At (a := a) l s46 48 := run46.2
  have w46 : HasWord s46 14 (flags a) := word_set (by decide) _
  have run48 := one_addi (src := 0) (dst := 31) e pc46 (by decide) (by decide) (by decide) 0 rfl 1 rfl
  let s48 := regStep l.actualEntry 48 s46 31 1
  have pc48 : At (a := a) l s48 50 := run48.2
  have w48 : HasWord s48 31 1 := word_set (by decide) _
  have run50 := one_slli (src := 31) (dst := 31) e pc48 (by decide) (by decide) (by decide) 1 w48 11 rfl
  let s50 := regStep l.actualEntry 50 s48 31 2048
  have pc50 : At (a := a) l s50 52 := run50.2
  have w50 : HasWord s50 31 2048 := word_set (by decide) _
  have w50a : HasWord s50 14 (flags a) :=
    regStep_keeps (regStep_keeps w46 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  have run52 := one_and (lhs := 14) (rhs := 31) (dst := 14) e pc50 (by decide)
    (by decide) (by decide) (by decide) _ _ w50a w50 rfl
  let s52 := regStep l.actualEntry 52 s50 14 (flags a &&& 2048)
  have pc52 : At (a := a) l s52 56 := run52.2
  have w52 : HasWord s52 14 (flags a &&& 2048) := word_set (by decide) _
  have run56 := one_branch (lhs := 14) (rhs := 0) (target := 178) e pc52 (by decide)
    .ne 122 _ 0 (by decide) (by decide) w52 rfl rfl (pc_relative _ _ rfl) (by decide)
  have cond : Condition.ne.holds (flags a &&& 2048) 0 = skipped a := by
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_iff.trans (mask_reset (flags a))
  dsimp only at run56
  rw [cond] at run56
  obtain ⟨path,pc⟩ := run56
  have path44 : Steps l.actualEntry [event p 44 [(.read,ptr p (input a).stream + 48,8)]] s s44 := by
    have ptr : s.regs.get? .x8 = some (streamPtr a) := h.ptr
    have pr : reg s .x8 = streamPtr a := by rw [reg,ptr]; rfl
    have obs : observe (address l.actualEntry 44) 44 s =
        event p 44 [(.read,Quic.StreamAcked.RISCV64.ptr p (input a).stream + 48,8)] := by
      unfold event
      rw [base]
      simp only [observe,pr]
      rfl
    rw [← obs]; exact run44.1
  have ran := path44.append (run46.1.append (run48.1.append (run50.1.append (run52.1.append path))))
  have scratch : Scratch s52 := h.scratch.regStep.regStep.regStep.regStep.regStep
  have keep2 : HasWord s52 2 (frame p) := by
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    exact h.sp
  have keep8 : HasWord s52 8 (streamPtr a) := by
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    exact h.ptr
  have keep9 : HasWord s52 9 (p.state) := by
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    exact h.state
  have keep13 : HasWord s52 13 ((input a).fin) := by
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    exact h.fin
  have keep19 : HasWord s52 19 ((input a).start) := by
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    exact h.start
  have keep20 : HasWord s52 20 ((input a).incoming.stop) := by
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    exact h.stop
  have keep12 : HasWord s52 12 (flags a) := by
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    apply regStep_keeps _ (by decide) (by decide) (by decide)
    exact w44
  cases test : skipped a <;> simp only [test,if_true,if_false,Bool.false_eq_true] at ran pc ⊢
  · refine ⟨_,?_,⟨skip_keeps keep2 (by decide) (by decide),pc.frame,h.saved,h.control.writes⟩,
      ?_,skip_keeps keep9 (by decide) (by decide),
      skip_keeps keep8 (by decide) (by decide),
      skip_keeps keep19 (by decide) (by decide),
      skip_keeps keep20 (by decide) (by decide),
      skip_keeps keep13 (by decide) (by decide),
      scratch.skipStep,skip_keeps keep12 (by decide) (by decide),h.writes⟩
    · unfold testTrace event
      rw [buffer_entry e]
      unfold event at ran
      rw [base] at ran
      exact ran
    · rw [buffer_entry e,test]; exact pc.pc
  · refine ⟨_,?_,⟨jump_keeps keep2 (by decide) (by decide),pc.frame,h.saved,h.control.writes⟩,
      ?_,jump_keeps keep9 (by decide) (by decide),
      jump_keeps keep8 (by decide) (by decide),
      jump_keeps keep19 (by decide) (by decide),
      jump_keeps keep20 (by decide) (by decide),
      jump_keeps keep13 (by decide) (by decide),
      scratch.jumpStep,jump_keeps keep12 (by decide) (by decide),h.writes⟩
    · unfold testTrace event
      rw [buffer_entry e]
      unfold event at ran
      rw [base] at ran
      exact ran
    · rw [buffer_entry e,test]; exact pc.pc

end Quic.StreamAcked.RISCV64

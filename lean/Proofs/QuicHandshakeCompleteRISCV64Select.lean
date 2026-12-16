import Proofs.QuicHandshakeCompleteRISCV64Test

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

structure Selected (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s 60
  base : HasWord s 10 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  firstWord : getLocal (buffers a) (bytes a s) 0 = conn a
  scratch : Scratch s
  bits : HasWord s 5 (chosen a)
  mode : HasWord s 6 (role a)
  view : View (buffers a) (arena a s) (staged (arena a a.initial) (index a))

def selectTrace (a : Invocation) : List Event :=
  let p := buffers a
  [event p 52] ++ if Server a then [event p 56] else []

theorem select_run (e : Loaded l a) (h : Tested a s) :
    ∃ t, Steps (buffers a).entry (selectTrace a) s t ∧ Selected a t := by
  let p := buffers a
  have entry : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 52 := ⟨by rw [← entry];exact h.pc,h.fixed.1⟩
  have br := one_branch (lhs := 6) (rhs := 0) (target := 60) e pc (by decide)
    .eq 8 (role a) 0 (by decide) (by decide) h.mode rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  by_cases srv : Server a
  · simp only [decide_eq_false ((as_server a).mp srv),Bool.false_eq_true,if_false] at br
    have r1 := br
    let s1 := skipStep l.actualEntry 52 s
    have pc1 : At (a := a) l s1 56 := r1.2
    have w1_2 : HasWord s1 2 (frame p) := skip_keeps h.sp (by decide) (by decide)
    have w1_9 : HasWord s1 9 (connection a) := skip_keeps h.connPtr (by decide) (by decide)
    have w1_10 : HasWord s1 10 (p.state) := skip_keeps h.base (by decide) (by decide)
    have w1_25 : HasWord s1 25 (reg a.initial .x25) := skip_keeps h.fixed.2.1 (by decide) (by decide)
    have w1_26 : HasWord s1 26 (reg a.initial .x26) := skip_keeps h.fixed.2.2.1 (by decide) (by decide)
    have w1_27 : HasWord s1 27 (reg a.initial .x27) := skip_keeps h.fixed.2.2.2 (by decide) (by decide)
    have w1_5 : HasWord s1 5 (flags a ||| 18) := skip_keeps h.bits (by decide) (by decide)
    have w1_6 : HasWord s1 6 (role a) := skip_keeps h.mode (by decide) (by decide)
    have r2 := one_ori (src := 5) (dst := 5) e pc1 (by decide) (by decide) (by decide)
      (flags a ||| 18) w1_5 72 rfl
    let s2 := regStep l.actualEntry 56 s1 5 ((flags a ||| 18) ||| 72)
    have pc2 : At (a := a) l s2 60 := r2.2
    have w2_2 : HasWord s2 2 (frame p) := regStep_keeps w1_2 (by decide) (by decide) (by decide)
    have w2_9 : HasWord s2 9 (connection a) := regStep_keeps w1_9 (by decide) (by decide) (by decide)
    have w2_10 : HasWord s2 10 (p.state) := regStep_keeps w1_10 (by decide) (by decide) (by decide)
    have w2_25 : HasWord s2 25 (reg a.initial .x25) := regStep_keeps w1_25 (by decide) (by decide) (by decide)
    have w2_26 : HasWord s2 26 (reg a.initial .x26) := regStep_keeps w1_26 (by decide) (by decide) (by decide)
    have w2_27 : HasWord s2 27 (reg a.initial .x27) := regStep_keeps w1_27 (by decide) (by decide) (by decide)
    have w2_6 : HasWord s2 6 (role a) := regStep_keeps w1_6 (by decide) (by decide) (by decide)
    have w2_5 : HasWord s2 5 ((flags a ||| 18) ||| 72) := word_set (by decide) _
    have hit : AtSite a s2 60 := by unfold AtSite;rw [buffer_entry e];exact pc2.pc
    refine ⟨s2,?_,⟨w2_2,⟨pc2.frame,w2_25,w2_26,w2_27⟩,h.saved,h.writes⟩,
      hit,w2_10,w2_9,h.firstWord,h.scratch.skipStep.regStep,?_,w2_6,h.view⟩
    · simp only [selectTrace,if_pos srv,event,buffer_entry e]
      exact r1.1.append r2.1
    · unfold chosen completed
      rw [if_pos srv]
      exact w2_5
  · have zero : role a = 0 := Classical.byContradiction fun ne => srv ((as_server a).mpr ne)
    simp only [zero,decide_true,if_true] at br
    have r1 := br
    let s1 := jumpStep l.actualEntry 52 s (address l.actualEntry 60)
    have pc1 : At (a := a) l s1 60 := r1.2
    have w1_2 : HasWord s1 2 (frame p) := jump_keeps h.sp (by decide) (by decide)
    have w1_9 : HasWord s1 9 (connection a) := jump_keeps h.connPtr (by decide) (by decide)
    have w1_10 : HasWord s1 10 (p.state) := jump_keeps h.base (by decide) (by decide)
    have w1_25 : HasWord s1 25 (reg a.initial .x25) := jump_keeps h.fixed.2.1 (by decide) (by decide)
    have w1_26 : HasWord s1 26 (reg a.initial .x26) := jump_keeps h.fixed.2.2.1 (by decide) (by decide)
    have w1_27 : HasWord s1 27 (reg a.initial .x27) := jump_keeps h.fixed.2.2.2 (by decide) (by decide)
    have w1_5 : HasWord s1 5 (flags a ||| 18) := jump_keeps h.bits (by decide) (by decide)
    have w1_6 : HasWord s1 6 (role a) := jump_keeps h.mode (by decide) (by decide)
    have hit : AtSite a s1 60 := by unfold AtSite;rw [buffer_entry e];exact pc1.pc
    refine ⟨s1,?_,⟨w1_2,⟨pc1.frame,w1_25,w1_26,w1_27⟩,h.saved,h.writes⟩,
      hit,w1_10,w1_9,h.firstWord,h.scratch.jumpStep,?_,w1_6,h.view⟩
    · simp only [selectTrace,if_neg srv,event,buffer_entry e]
      exact r1.1
    · unfold chosen completed
      rw [if_neg srv]
      exact w1_5

end Quic.HandshakeComplete.Machine.RISCV64

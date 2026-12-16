import Proofs.QuicDetectLossRISCV64Granularity
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 900000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def cutoffTrace (p : Buffers) (x : Expected.Input) :=
  [event p 124 [(.read,p.state+208,8)],event p 128,event p 132] ++
    if (delayW x).toNat ≤ (clockW x).toNat then [] else [event p 136]

theorem cutoff_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : DelayReady a s 124) :
    ∃ t, Steps (buffers a).entry (cutoffTrace (buffers a) a.input.x) s t ∧ WithCutoff a t := by
  let p := buffers a
  have pc : At (a := a) l s 124 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have f := a.input.nowField
  have scope : canRead p (p.state+208) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load8 (src := 25) (dst := 5) e pc (by decide) (by decide) (by decide)
    p.state h.base 208 rfl (p.state+208) rfl scope
  have val : mappedBytes (mapping a s) (p.state+208) 8 = clockW a.input.x :=
    (prior_word h.view e f).trans (a.input.clock valid)
  dsimp only at rd
  rw [val] at rd
  let u := regStep l.actualEntry 124 s 5 (clockW a.input.x)
  have cu : At (a := a) l u 128 := rd.2
  have now : HasWord u 5 (clockW a.input.x) := word_set (by decide) _
  have d : HasWord u 20 (delayW a.input.x) := regStep_keeps h.delay (by decide) (by decide) (by decide)
  have sub := one_sub (lhs := 5) (rhs := 20) (dst := 21) e cu (by decide) (by decide) (by decide)
    (by decide) (clockW a.input.x) (delayW a.input.x) now d rfl
  let v := regStep l.actualEntry 128 u 21 (clockW a.input.x-delayW a.input.x)
  have cv : At (a := a) l v 132 := sub.2
  have ready : HasWord v 20 (delayW a.input.x) := regStep_keeps d (by decide) (by decide) (by decide)
  have diff : HasWord v 21 (clockW a.input.x-delayW a.input.x) := word_set (by decide) _
  have br := one_branch (lhs := 5) (rhs := 20) (target := 138) e cv (by decide)
    .ge 6 (clockW a.input.x) (delayW a.input.x) (by decide) (by decide)
    (regStep_keeps now (by decide) (by decide) (by decide)) ready rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq] at br
  have x : s.regs.get? .x25 = some p.state := h.base
  unfold cutoffTrace event
  rw [buffer_entry e]
  by_cases enough : (delayW a.input.x).toNat ≤ (clockW a.input.x).toNat
  · rw [if_pos enough,if_pos enough] at br
    rw [if_pos enough]
    refine ⟨_,?_, ⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view,
    jump_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,jump_keeps ready (by decide) (by decide),?_⟩
    · simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append,List.append_nil,p]
        using rd.1.append (sub.1.append br.1)
    · rw [cutoffW,wordCutoff,if_pos enough]
      exact jump_keeps diff (by decide) (by decide)
  · rw [if_neg enough,if_neg enough] at br
    rw [if_neg enough]
    let w := skipStep l.actualEntry 132 v
    have cw : At (a := a) l w 136 := br.2
    have li := one_addi (src := 0) (dst := 21) e cw (by decide) (by decide) (by decide) 0 rfl (-1) rfl
    let t := regStep l.actualEntry 136 w 21 (-1)
    refine ⟨t,?_,⟨⟨regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),li.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact li.2.pc,
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),
    h.scratch.regStep.regStep.skipStep.regStep,
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide),h.view,
    regStep_keeps (skip_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide) (by decide)⟩,
      regStep_keeps (skip_keeps (ready) (by decide) (by decide)) (by decide) (by decide) (by decide),?_⟩
    · simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append,p]
        using rd.1.append (sub.1.append (br.1.append li.1))
    · rw [cutoffW,wordCutoff,if_neg enough]
      exact word_set (by decide) _

end Quic.DetectLoss.Machine.RISCV64

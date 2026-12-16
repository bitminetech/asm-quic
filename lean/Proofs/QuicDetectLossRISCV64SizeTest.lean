import Proofs.QuicDetectLossScanRead
import Proofs.QuicDetectLossRISCV64SeedRun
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def sizeTrace (p : Buffers) (c : Address) :=
  [event p 148,event p 152 [(.read,c+2216,8)],event p 156]

theorem size_run (e : Loaded l a) (valid : a.input.x.space ≤ 2) (h : Initialized a s 148) :
    ∃ t, Steps (buffers a).entry (sizeTrace (buffers a) (connection a)) s t ∧
      Initialized a t (if a.input.x.occupied = [] then 448 else 160) := by
  let p := buffers a
  have f : Field p (connection a+2216) (a.input.c+2216) :=
    a.input.connField 2216 (by decide) (by decide)
  have pc : At (a := a) l s 148 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have ad := one_addi (src := 9) (dst := 31) e pc (by decide) (by decide) (by decide)
    (connection a) h.connPtr 2047 rfl
  let u := regStep l.actualEntry 148 s 31 (connection a+2047)
  have cu : At (a := a) l u 152 := ad.2
  have scope : canRead p (connection a+2216) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have ptr : HasWord u 31 (connection a+2047) := word_set (by decide) _
  have rd := one_load8 (src := 31) (dst := 5) e cu (by decide) (by decide) (by decide)
    (connection a+2047) ptr 169 rfl (connection a+2216) (by rw [BitVec.add_assoc];rfl) scope
  let count := RangesAdd.readWord (clearView a) (a.input.c+2216)
  have num : count = 0 ↔ a.input.x.occupied = [] := empty_test a.input valid
  have val : mappedBytes (mapping a u) (connection a+2216) 8 = count := prior_word (s := u) h.view e f
  dsimp only at rd
  rw [val] at rd
  let v := regStep l.actualEntry 152 u 5 count
  have cv : At (a := a) l v 156 := rd.2
  have br := one_branch (lhs := 5) (rhs := 0) (target := 448) e cv (by decide)
    .eq 292 count 0 (by decide) (by decide) (word_set (by decide) _) rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [decide_eq_true_eq,beq_iff_eq,num] at br
  have x : u.regs.get? .x31 = some (connection a+2047) := ptr
  unfold sizeTrace event
  rw [buffer_entry e]
  by_cases zero : a.input.x.occupied = []
  · rw [if_pos zero,if_pos zero] at br
    rw [if_pos zero]
    refine ⟨_,?_,⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view,
    jump_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      jump_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.seeds⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append,
      BitVec.add_assoc,show (2047 : Address)+169 = 2216 by decide] using ad.1.append (rd.1.append br.1)
  · rw [if_neg zero,if_neg zero] at br
    rw [if_neg zero]
    refine ⟨_,?_,⟨⟨skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,
    skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.skipStep,
    skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view,
    skip_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      skip_keeps (regStep_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.seeds⟩
    simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append,
      BitVec.add_assoc,show (2047 : Address)+169 = 2216 by decide] using ad.1.append (rd.1.append br.1)

end Quic.DetectLoss.Machine.RISCV64

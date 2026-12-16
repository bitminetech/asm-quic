import Proofs.QuicRefLostRISCV64ReadRetry
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




def earlierTrace (p : Buffers) (v : Address) : List Event :=
  [event p 88 [(.read,v+384,8)],event p 92]

structure Compared (a : Invocation) (s : RAMMachine) : Prop extends Crypto a s where
  pc : AtSite a s (if retryAt a < sentWord a then 96 else 246)
  data : HasWord s 5 (retryAt a)

theorem earlier_run (e : Loaded l a) (h : RetryReady a s) :
    ∃ t, Steps (buffers a).entry (earlierTrace (buffers a) (spacePtr a)) s t ∧ Compared a t := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have c : At (a := a) l s 88 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have f := sent_field a
  have rd := one_load8 (src := 10) (dst := 6) e c (by decide) (by decide) (by decide)
    (spacePtr a) h.ptr 384 rfl (spacePtr a+384) rfl
    ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  dsimp only at rd
  rw [h.sent e] at rd
  let u := regStep l.actualEntry 88 s 6 (sentWord a)
  have cu : At (a := a) l u 92 := rd.2
  have data : HasWord u 5 (retryAt a) :=
    regStep_keeps h.startValue (by decide) (by decide) (by decide)
  have branch := one_branch (lhs := 5) (rhs := 6) (target := 246) e cu (by decide)
    .ge 154 (retryAt a) (sentWord a) (by decide) (by decide) data (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at branch
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at branch
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have ptr : HasWord u 10 (spacePtr a) := regStep_keeps h.ptr (by decide) (by decide) (by decide)
  have rf : HasWord u 8 (frameRef a) := regStep_keeps h.refPtr (by decide) (by decide) (by decide)
  have x10 : s.regs.get? .x10 = some (spacePtr a) := h.ptr
  by_cases lt : retryAt a < sentWord a
  · have cond : ¬ (sentWord a).toNat ≤ (retryAt a).toNat := by rw [BitVec.lt_def] at lt;omega
    simp only [if_neg cond] at branch
    let t := skipStep l.actualEntry 92 u
    refine ⟨t,?_,⟨⟨skip_keeps sp (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      skip_keeps rf (by decide) (by decide),h.stack,h.scratch.regStep.skipStep,skip_keeps ptr (by decide) (by decide)⟩,?_,
      skip_keeps data (by decide) (by decide)⟩
    · unfold earlierTrace event
      rw [buffer_entry e]
      simpa only [observe,reg,x10,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append branch.1
    · unfold AtSite;rw [if_pos lt,buffer_entry e];exact branch.2.pc
  · have cond : (sentWord a).toNat ≤ (retryAt a).toNat := by rw [BitVec.lt_def] at lt;omega
    simp only [if_pos cond] at branch
    let t := jumpStep l.actualEntry 92 u (address l.actualEntry 246)
    refine ⟨t,?_,⟨⟨jump_keeps sp (by decide) (by decide),branch.2.frame,h.saved,h.writes⟩,
      jump_keeps rf (by decide) (by decide),h.stack,h.scratch.regStep.jumpStep,jump_keeps ptr (by decide) (by decide)⟩,?_,
      jump_keeps data (by decide) (by decide)⟩
    · unfold earlierTrace event
      rw [buffer_entry e]
      simpa only [observe,reg,x10,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append branch.1
    · unfold AtSite;rw [if_neg lt,buffer_entry e];exact branch.2.pc

end Quic.RefLost.RISCV64

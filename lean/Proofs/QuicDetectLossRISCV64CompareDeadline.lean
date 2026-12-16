import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Due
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


variable {i off : Nat} {item : Expected.Slot}

def compareDeadlineTrace (p : Buffers) (addr : Address) :=
  [event p 296 [(.read,addr+56,8)],event p 300]

theorem compareDeadline_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (h : Visiting a s i item 296) (sum : HasWord s 28 (candidateW a.input item))
    : ∃ t, Steps (buffers a).entry (compareDeadlineTrace (buffers a) (spacePtr a)) s t ∧
      Visiting a t i item (if (deadlineW a.input.x i).toNat ≤ (candidateW a.input item).toNat then 196 else 304) ∧ HasWord t 28 (candidateW a.input item) := by
  let p := buffers a
  have f := timer_field a
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have val := Progress.deadlineWord (a := a.input) h.progress valid
  have pc : At (a := a) l s 296 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have scope : canRead p (spacePtr a+56) 8 := ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have rd := one_load8 (src := 19) (dst := 29) e pc (by decide) (by decide) (by decide)
    (spacePtr a) h.ptr 56 rfl (spacePtr a+56) rfl scope
  have cur : mappedBytes (mapping a s) (spacePtr a+56) 8 = deadlineW a.input.x i :=
    (prior_word same e f).trans val
  dsimp only at rd
  rw [cur] at rd
  let u := regStep l.actualEntry 296 s 29 (deadlineW a.input.x i)
  have cu : At (a := a) l u 300 := rd.2
  have br := one_branch (lhs := 28) (rhs := 29) (target := 196) e cu (by decide)
    .ge (-104) (candidateW a.input item) (deadlineW a.input.x i) (by decide) (by decide)
    (regStep_keeps sum (by decide) (by decide) (by decide)) (word_set (by decide) _) rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq] at br
  have ptr : s.regs.get? .x19 = some (spacePtr a) := h.ptr
  unfold compareDeadlineTrace event
  rw [buffer_entry e]
  by_cases test : (deadlineW a.input.x i).toNat ≤ (candidateW a.input item).toNat
  · rw [if_pos test,if_pos test] at br
    rw [if_pos test]
    refine ⟨_,?_,
      ⟨⟨jump_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    jump_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.jumpStep,
    jump_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    jump_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      jump_keeps (regStep_keeps (sum) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
    simpa only [observe,reg,ptr,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append br.1
  · rw [if_neg test,if_neg test] at br
    rw [if_neg test]
    refine ⟨_,?_,
      ⟨⟨skip_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact br.2.pc,h.atSlot,h.progress,
    skip_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.skipStep,
    skip_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.delay) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.cutoff) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.latest) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (h.cursor) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    skip_keeps (regStep_keeps (h.record) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      skip_keeps (regStep_keeps (sum) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
    simpa only [observe,reg,ptr,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append br.1

end Quic.DetectLoss.Machine.RISCV64

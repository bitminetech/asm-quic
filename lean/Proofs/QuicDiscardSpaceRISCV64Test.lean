import Proofs.QuicDiscardSpaceRISCV64Point
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



def testTrace (p : Buffers) (v : Address) : List Event :=
  [event p 50 [(.read,v,8)],event p 54,event p 58]

theorem test_run (e : Loaded l a) (h : Pointed a s 50) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a) (pn a)) s t ∧
      Pointed a t (if repeated a then 156 else 62) := by
  let p := buffers a
  have rd := prior_word h.view e (flag_field a)

  have base := buffer_entry e
  have pc : At (a := a) l s 50 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have scope : canRead p (pn a) 8 :=
    ⟨by decide,(flag_field a).aligned e.geometry,.inl ((flag_field a).area e.geometry)⟩
  have load := one_load8 (src := 19) (dst := 5) e pc (by decide) (by decide) (by decide)
    (pn a) h.ptr 0 rfl (pn a) (by change pn a + 0 = _;simp) scope
  dsimp only at load
  rw [rd] at load
  let u := regStep l.actualEntry 50 s 5 (flags a)
  have cu : At (a := a) l u 54 := load.2
  have mask := one_andi (src := 5) (dst := 5) e cu (by decide) (by decide) (by decide)
    (flags a) (word_set (by decide) _) 4 rfl
  let v := regStep l.actualEntry 54 u 5 (flags a &&& 4)
  have cv : At (a := a) l v 58 := mask.2
  have br := one_branch (lhs := 5) (rhs := 0) (target := 156) e cv (by decide)
    .ne 98 (flags a &&& 4) 0 (by decide) (by decide)
    (word_set (by decide) _) rfl rfl (pc_relative _ _ rfl) (by decide)
  have bit : Quic.HeapFree.RISCV64.Condition.holds .ne (flags a &&& 4) 0 = repeated a := by
    rw [← flag_mask]
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,bne_iff_ne]
  dsimp only at br
  rw [bit] at br
  have loc : s.regs.get? .x19 = some (pn a) := h.ptr
  have obs : observe (address l.actualEntry 50) 50 s = event p 50 [(.read,pn a,8)] := by
    unfold event
    rw [show p.entry = l.actualEntry from base]
    simp [observe,reg,loc]
  rw [obs] at load
  unfold testTrace event
  unfold event at load
  rw [base] at load ⊢
  cases b : repeated a <;> rw [b] at br
  · exact ⟨_,load.1.append (mask.1.append br.1),
      ⟨skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [base];exact br.2.pc,
      skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.request) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      h.scratch.regStep.regStep.skipStep,h.view,
      skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      skip_keeps (regStep_keeps (regStep_keeps (h.success) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩
  · exact ⟨_,load.1.append (mask.1.append br.1),
      ⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by rw [base];exact br.2.pc,
      jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.request) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      h.scratch.regStep.regStep.jumpStep,h.view,
      jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
      jump_keeps (regStep_keeps (regStep_keeps (h.success) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩

end Quic.DiscardSpace.Machine.RISCV64

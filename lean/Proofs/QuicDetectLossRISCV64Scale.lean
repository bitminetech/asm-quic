import Proofs.QuicDetectLossRISCV64DelayOps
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
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def scaleTrace (p : Buffers) := [event p 100,event p 104,event p 106]

theorem ge_test (x y : Address) : Quic.HeapFree.RISCV64.Condition.ge.holds x y =
    decide (y.toNat ≤ x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Quic.HeapFree.RISCV64.Condition.holds,BitVec.le_def]

theorem scale_run (e : Loaded l a) (h : Maximum a s) :
    ∃ t, Steps (buffers a).entry (scaleTrace (buffers a)) s t ∧
      Scaled a t (if (scaledW a.input.x).toNat < (maxW a.input.x).toNat then 110 else 114) := by
  let p := buffers a
  have pc : At (a := a) l s 100 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have shr := one_srli (src := 5) (dst := 20) e pc (by decide) (by decide) (by decide)
    (maxW a.input.x) h.rtt 3 rfl
  let u := regStep l.actualEntry 100 s 20 (maxW a.input.x >>> (3 : Nat))
  have cu : At (a := a) l u 104 := shr.2
  have rtt : HasWord u 5 (maxW a.input.x) := regStep_keeps h.rtt (by decide) (by decide) (by decide)
  have add := one_add (lhs := 20) (rhs := 5) (dst := 20) e cu (by decide) (by decide)
    (by decide) (by decide) (maxW a.input.x >>> (3 : Nat)) (maxW a.input.x)
    (word_set (by decide) _) rtt rfl
  dsimp only at add
  rw [BitVec.add_comm (maxW a.input.x >>> (3 : Nat))] at add
  let v := regStep l.actualEntry 104 u 20 (scaledW a.input.x)
  have cv : At (a := a) l v 106 := add.2
  have amount : HasWord v 20 (scaledW a.input.x) := word_set (by decide) _
  have br := one_branch (lhs := 20) (rhs := 5) (target := 114) e cv (by decide)
    .ge 8 (scaledW a.input.x) (maxW a.input.x) (by decide) (by decide) amount
    (regStep_keeps rtt (by decide) (by decide) (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  simp only [ge_test,decide_eq_true_eq] at br
  unfold scaleTrace event
  rw [buffer_entry e]
  by_cases high : (scaledW a.input.x).toNat < (maxW a.input.x).toNat
  · rw [if_neg (Nat.not_le.mpr high),if_neg (Nat.not_le.mpr high)] at br
    rw [if_pos high]
    exact ⟨_,shr.1.append (add.1.append br.1),⟨⟨skip_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,
    skip_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    skip_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.skipStep,
    skip_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view,
    skip_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      skip_keeps amount (by decide) (by decide)⟩
  · rw [if_pos (Nat.le_of_not_lt high),if_pos (Nat.le_of_not_lt high)] at br
    rw [if_neg high]
    exact ⟨_,shr.1.append (add.1.append br.1),⟨⟨jump_keeps (regStep_keeps (regStep_keeps (h.sp) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,
    jump_keeps (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.index) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    jump_keeps (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),
    h.scratch.regStep.regStep.jumpStep,
    jump_keeps (regStep_keeps (regStep_keeps (h.ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide),h.view,
    jump_keeps (regStep_keeps (regStep_keeps (h.number) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide)⟩,
      jump_keeps amount (by decide) (by decide)⟩

end Quic.DetectLoss.Machine.RISCV64

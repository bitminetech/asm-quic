import Proofs.QuicUnprotectRISCV64Stage

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition)

theorem initializedJump (h : Native.Initialized t) : Native.Initialized (jumped t x y) := by
  unfold jumped stage
  repeat apply Native.initialized_put
  exact h

theorem branchTest (e : Entry p base s perm) :
    Condition.ne.holds (((pointers s).hp.sample ||| (pointers s).source) &&&
      sign_extend (m:=64) (7 : BitVec 12)) 0 = decide ((pointers s).source.toNat%8 ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [Condition.holds,decide_eq_true_eq,decide_eq_true_eq]
  exact not_congr (alignedPair _ _ (e.buffers.child (Nat.le_refl _)).sampleAligned)

def alignLog (base : Address) := [quiet base 78,quiet base 82,quiet base 84]

theorem alignPath (e : Entry p base s perm) (h : Armed p s t) (pos : At p base s t 78) :
    ∃ u, Path base t (alignLog base) u ∧ Armed p s u ∧
      At p base s u (if (pointers s).source.toNat%8 = 0 then 86 else 96) := by
  obtain ⟨p78,a82⟩ := pos.orReg e h.dst h.src (.inr (valid 10 (by decide)))
    (.inr (valid 11 (by decide))) 12 (valid 12 (by decide)) site78
  obtain ⟨p82,a84⟩ := a82.andi e (written a82 (by decide)) (valid 12 (by decide)) 7 site82
  obtain ⟨p84,a⟩ := a84.branch (dest:=96) e (written a84 (by decide)) (.inr (valid 12 (by decide)))
    (zero _) (.inl rfl) .ne 12 site84 (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  rw [branchTest e] at p84 a
  by_cases al : (pointers s).source.toNat%8 = 0
  · simp only [al,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false] at p84 a
    rw [if_pos al]
    exact ⟨_,p78.trans (p82.trans p84),
      ⟨⟨((carried a84 (carried a82 h.sp (by decide)) (by decide)).skip),
      ((carried a84 (carried a82 h.key (by decide)) (by decide)).skip),
      ((carried a84 (carried a82 h.packet (by decide)) (by decide)).skip),
      ((carried a84 (carried a82 h.off (by decide)) (by decide)).skip),
      ((carried a84 (carried a82 h.scratch (by decide)) (by decide)).skip),h.slots,
      (initializedSkip (initializedSet (initializedSet h.init))),h.same,
      ((carried a84 (carried a82 h.dst (by decide)) (by decide)).skip),
      ((carried a84 (carried a82 h.src (by decide)) (by decide)).skip)⟩,h.count⟩,a⟩
  · simp only [ne_eq,al,not_false_eq_true,decide_true,if_true] at p84 a
    rw [if_neg al]
    exact ⟨_,p78.trans (p82.trans p84),
      ⟨⟨((carried a84 (carried a82 h.sp (by decide)) (by decide)).jump),
      ((carried a84 (carried a82 h.key (by decide)) (by decide)).jump),
      ((carried a84 (carried a82 h.packet (by decide)) (by decide)).jump),
      ((carried a84 (carried a82 h.off (by decide)) (by decide)).jump),
      ((carried a84 (carried a82 h.scratch (by decide)) (by decide)).jump),h.slots,
      (initializedJump (initializedSet (initializedSet h.init))),h.same,
      ((carried a84 (carried a82 h.dst (by decide)) (by decide)).jump),
      ((carried a84 (carried a82 h.src (by decide)) (by decide)).jump)⟩,h.count⟩,a⟩

end Quic.Unprotect.RISCV64

import Proofs.QuicOnFinRISCV64Advance

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


theorem copyStep (e : Entry p base s perm) (h : Loop p base s t i) (hi : i < 32)
    (ok : Quic.OnFin.length (pointers base s) = 32) :
    ∃ u, Path base t (stepLog base s i) u ∧ Loop p base s u (i+1) := by
  obtain ⟨q,path,r⟩ := copyPart e h hi ok
  obtain ⟨v,path',h'⟩ := advance e r hi
  have g := h'.pos
  have hg := h'.saved
  have rem := h'.remaining
  have dest : offset base 108 + sign_extend (m:=64) (-14 : BitVec 13) = offset base 94 := by
    rw [offset,BitVec.add_assoc];rfl
  obtain ⟨p108,k⟩ := g.branch e rem (.inr (valid 6 (by decide))) (zero _) (.inl rfl)
    .ne (-14) site108 dest (by decide)
  have flag : Condition.ne.holds (BitVec.ofNat 64 (32 - (i+1))) 0 = decide (i+1 < 32) := by
    change decide (BitVec.ofNat 64 (32 - (i+1)) ≠ 0) = _
    apply Bool.eq_iff_iff.mpr
    simp [← BitVec.toNat_inj,Nat.mod_eq_of_lt (show 32 - (i+1) < 2^64 by omega)] <;> omega
  rw [flag] at p108 k
  by_cases more : i+1 < 32
  · simp only [decide_eq_true more,if_true] at p108 k
    refine ⟨_,path.trans (path'.trans p108),?_,
      ⟨⟨hg.sp.jump,hg.slots,hg.data,hg.mac⟩,hg.copied⟩,h'.src.jump,h'.output.jump,h'.dst.jump,rem.jump⟩
    rw [if_pos more]
    exact k
  · simp only [decide_eq_false more,Bool.false_eq_true,if_false] at p108 k
    refine ⟨_,path.trans (path'.trans p108),?_,
      ⟨⟨hg.sp.skip,hg.slots,hg.data,hg.mac⟩,hg.copied⟩,h'.src.skip,h'.output.skip,h'.dst.skip,rem.skip⟩
    rw [if_neg more]
    exact k

end Quic.OnFin.RISCV64

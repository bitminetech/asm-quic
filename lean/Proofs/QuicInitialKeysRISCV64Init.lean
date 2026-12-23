import Proofs.QuicInitialKeysRISCV64Save
noncomputable section
namespace Quic.InitialKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


def initLog (base : Address) (s : RAMMachine) :=
  saveLog base s ++ [quiet base 36,quiet base 38,quiet base 40]

structure Tested (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t (if count p s ≤ 20 then 44 else 54)
  kept : Held p s t
  status : HasWord t 10 2

theorem test (e : Entry p base s perm) :
    ∃ u, Path base s (initLog base s) u ∧ Tested p base s u := by
  obtain ⟨t,run,a36,h36⟩ := save e
  obtain ⟨p36,a38⟩ := a36.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 2 site36
  rw [show (0 : Address) + sign_extend (m:=64) (2 : BitVec 12) = 2 from BitVec.zero_add _] at p36 a38
  have h38 := heldSet a38 h36 (by decide)
  obtain ⟨p38,a40⟩ := a38.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 20 site38
  rw [show (0 : Address) + sign_extend (m:=64) (20 : BitVec 12) = 20 from BitVec.zero_add _] at p38 a40
  have h40 := heldSet a40 h38 (by decide)
  have bad := carried a40 (written a38 (by decide)) (by decide)
  obtain ⟨p40,last⟩ := a40.bltu e (written a40 (by decide)) (.inr (valid 5 (by decide)))
    h40.arg (.inr (valid 19 (by decide))) 14 site40
    (show offset base 40 + sign_extend (m:=64) (14 : BitVec 13) = offset base 54 by
      unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  have n : (BitVec.ofNat 64 (count p s)).toNat = count p s := by rw [count,BitVec.ofNat_toNat];rfl
  rw [n] at last p40
  by_cases ok : count p s ≤ 20
  · simp only [if_neg (show ¬decide ((20 : Address).toNat < count p s) = true by
        change ¬decide (20 < count p s) = true;simp [ok])] at last p40
    refine ⟨_,run.trans (p36.trans (p38.trans p40)),?_,h40.skip,bad.skip⟩
    rwa [if_pos ok]
  · simp only [if_pos (show decide ((20 : Address).toNat < count p s) = true by
        exact decide_eq_true (show 20 < count p s by omega))] at last p40
    refine ⟨_,run.trans (p36.trans (p38.trans p40)),?_,h40.jump,bad.jump⟩
    rwa [if_neg ok]

#print axioms test
end Quic.InitialKeys.RISCV64

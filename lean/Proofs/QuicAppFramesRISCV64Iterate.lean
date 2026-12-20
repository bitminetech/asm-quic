import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64FieldByte

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

theorem iterateField (e : Loaded l a) (m : Moving l a base start j s i (n+1)) :
    ∃ t, Path engine .linuxRV a.b (iterLog a.b start j i) s t ∧
      Moving l a base start j t (i+1) n := by
  obtain ⟨u,first,h⟩ := copyFieldByte e m
  have endAt := h.remaining
  have branch := one_branch e h.active.atSite (lhs := 11) (rhs := 0) (target := loopPC j)
    (by cases j <;> decide +kernel) (decodeLoop14 j u (e.controls _ h.active.atSite.frame).2.1) .ne (-14)
    _ 0 (.inr (validReg _ (by decide))) (.inl rfl) h.left rfl rfl
    (by cases j <;> unfold address <;> rw [BitVec.add_assoc] <;> rfl) (by cases j <;> decide)
  have test : Quic.HeapFree.RISCV64.Condition.ne.holds (BitVec.ofNat 64 n) 0 =
      decide (n ≠ 0) := decide_eq_decide.mpr (not_congr (remainingZero endAt))
  have log :
      (iterLog a.b start j i).take 5 ++
        [observe (address l.actualEntry (loopPC j+14)) (loopPC j+14) u] =
      iterLog a.b start j i := by
    rw [← e.located.entry]
    cases j <;> rfl
  simp only [test,decide_eq_true_eq] at branch
  by_cases zero : n = 0
  · rw [if_neg (fun ne => ne zero),if_neg (fun ne => ne zero),
      show instructionWidth (loopPC j+14) = 2 by cases j <;> rfl] at branch
    have path := first.append branch.1.path
    rw [log] at path
    refine ⟨_,path,?_,h.filled,endAt,skip_keeps h.src (by decide) (by decide),
      skip_keeps h.left (by decide) (by decide),fun eq => skip_keeps (h.retirement eq) (by decide) (by decide)⟩
    rw [progressPC,if_pos zero]
    exact h.active.skipNext branch.2
  · rw [if_pos zero,if_pos zero] at branch
    have path := first.append branch.1.path
    rw [log] at path
    refine ⟨_,path,?_,h.filled,endAt,jump_keeps h.src (by decide) (by decide),
      jump_keeps h.left (by decide) (by decide),fun eq => jump_keeps (h.retirement eq) (by decide) (by decide)⟩
    rw [progressPC,if_neg zero]
    exact h.active.jumpNext branch.2

end Quic.AppFrames.RISCV64

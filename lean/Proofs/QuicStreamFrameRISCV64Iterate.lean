import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64FieldByte

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {j : Field} {i n : Nat}

theorem iterateField (e : Loaded l a) (m : Moving l a fit j s i (n+1)) :
    ∃ t, Path engine .linuxRV a.b (iterLog a.b fit j i) s t ∧
      Moving l a fit j t (i+1) n := by
  obtain ⟨u,first,h⟩ := copyFieldByte e m
  have endAt := h.remaining
  have branch := one_branch e h.pc (lhs := 12) (rhs := 0) (target := loopPC j)
    (by cases j <;> decide +kernel) (decodeLoop14 j u (e.controls _ h.pc.frame).2.1) .ne (-14)
    _ 0 (.inr (validReg _ (by decide))) (.inl rfl) h.left rfl rfl
    (by cases j <;> unfold address <;> rw [BitVec.add_assoc] <;> rfl) (by cases j <;> decide)
  have test : Quic.HeapFree.RISCV64.Condition.ne.holds (BitVec.ofNat 64 n) 0 =
      decide (n ≠ 0) := decide_eq_decide.mpr (not_congr (remainingZero endAt))
  have log :
      (iterLog a.b fit j i).take 5 ++
        [observe (address l.actualEntry (loopPC j+14)) (loopPC j+14) u] =
      iterLog a.b fit j i := by
    rw [← e.located.entry]
    cases j <;> rfl
  simp only [test,decide_eq_true_eq] at branch
  have same := h.filled.restore e.geometry
  by_cases zero : n = 0
  · rw [if_neg (fun ne => ne zero),if_neg (fun ne => ne zero),
      show instructionWidth (loopPC j+14) = 2 by cases j <;> rfl] at branch
    have path := first.append branch.1.path
    rw [log] at path
    refine ⟨_,path,⟨⟨?_,h.filled,h.dst.skip,h.stream.skip,h.request.skip,h.packet.skip,h.report.skip,
      h.count.skip,h.total.skip,h.selectedFin.skip⟩,endAt,h.src.skip,h.left.skip⟩⟩
    rw [progressPC,if_pos zero]
    exact ⟨branch.2.reset,h.sp.skip,same⟩
  · rw [if_pos zero,if_pos zero] at branch
    have path := first.append branch.1.path
    rw [log] at path
    refine ⟨_,path,⟨⟨?_,h.filled,h.dst.jump,h.stream.jump,h.request.jump,h.packet.jump,h.report.jump,
      h.count.jump,h.total.jump,h.selectedFin.jump⟩,endAt,h.src.jump,h.left.jump⟩⟩
    rw [progressPC,if_neg zero]
    exact ⟨branch.2.reset,h.sp.jump,same⟩

end Quic.StreamFrame.RISCV64

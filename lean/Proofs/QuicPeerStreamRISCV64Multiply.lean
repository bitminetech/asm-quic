import Proofs.QuicPeerStreamRISCV64Repeat
import Proofs.QuicPeerStreamLast

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {i : Nat}

private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v : Baseline.Address) :
    mult_to_bits_half .Signed .Signed v (352 : Baseline.Address) .Low = v * 352 := by
  change ((BitVec.ofInt 129 (v.toInt * (352 : Baseline.Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem mul_stride_effect {s after : RAMMachine} (lhs rhs dst : regidx) (index : Baseline.Address)
    (cursor : (rX_bits lhs).run s = .ok index s)
    (stride : (rX_bits rhs).run s = .ok 352 s)
    (written : (wX_bits dst (index * 352)).run s = .ok () after) :
    (execute_MUL rhs lhs dst { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_MUL, run_bind, cursor, stride, run_pure]
  erw [lowMul, written]
  rfl

theorem mulIndex (e : Loaded load a) (h : At (a := a) load s 170)
    (v : Address) (left : HasWord s 13 v) (right : HasWord s 14 352) :
    Runs a [observe (address load.actualEntry 170) 170 s] s
      (regStep load.actualEntry 170 s 13 (v * 352)) ∧
    At (a := a) load (regStep load.actualEntry 170 s 13 (v * 352)) 174 := by
  apply one_reg e h (by decide) (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  exact mul_stride_effect (r 13) (r 14) (r 13) v
    (stage_reads _ _ 13 _ (.inr (validReg _ (by decide))) left)
    (stage_reads _ _ 14 _ (.inr (validReg _ (by decide))) right)
    (xregWrite _ 13 (validReg _ (by decide)) _)

end Quic.PeerStream.RISCV64

import Proofs.QuicOnStreamFrameARM64Call
import Proofs.QuicOnStreamFrameArithmetic

namespace Quic.OnStreamFrame.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem addWord (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64,BitVec.toNat_add,BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65),Nat.add_comm]

theorem addCarry (a b : Address) :
    (AddWithCarry64 a b false).2.c = decide (2^64 ≤ a.toNat + b.toNat) := by
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have hA := a.isLt
  have hB := b.isLt
  have sumNat : sum.toNat = a.toNat + b.toNat := by
    simp only [sum, BitVec.zero_add, BitVec.toNat_add, BitVec.toNat_setWidth]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]

end Quic.OnStreamFrame.ARM64

import Proofs.QuicDetectLossARM64Maximum
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

theorem additionCarry (a b : Word) :
    (AddWithCarry64 a b false).2.c = decide (2^64 ≤ a.toNat + b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  let sum := 0#65 + (b.setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  rw [Nat.add_comm b.toNat a.toNat]

theorem noCarryAdd (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

theorem comparisonCarry (a b : Word) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem subWord (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

structure Scaled (a : Invocation os) (s : State) (off : Nat) : Prop extends ClockState a s off where
  amount : reg s 22 = (scaledW a.input.x)

structure DelayReady (a : Invocation os) (s : State) (off : Nat) : Prop extends ClockState a s off where
  delay : reg s 22 = (delayW a.input.x)

end Quic.DetectLoss.Machine.ARM64

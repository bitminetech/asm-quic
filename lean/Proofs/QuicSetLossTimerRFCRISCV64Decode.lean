import Expected.QuicSetLossTimerRFCRISCV64Decode
import Proofs.QuicCloseTimerRISCV64SuffixSteps

noncomputable section
namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (decodeRegister pauseEnabled)

set_option maxRecDepth 100000

theorem widths : WidthsExpected := by unfold WidthsExpected; decide +kernel

private theorem decodeMul (s : RAMMachine) (i : BitVec 3)
    (known : i = 0 ∨ i = 3) :
    (encdec_mul_op_backwards i).run s =
      .ok (if i = 0 then ⟨.Low, .Signed, .Signed⟩ else ⟨.High, .Unsigned, .Unsigned⟩) s := by
  rcases known with rfl | rfl <;> rfl

theorem creditDecode : CreditDecodeExpected := by
  intro s noLanding mul zmmul
  have lo : wordAt 100 = 0x026283b3 := by decide +kernel
  have hi : wordAt 104 = 0x0262be33 := by decide +kernel
  rw [lo, hi]
  constructor
  · unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled, noLanding, mul, zmmul,
        show Sail.BitVec.extractLsb (0x026283b3 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
        decodeMul s 0 (Or.inl rfl), ↓reduceIte]
    rfl
  · unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, decodeRegister, pauseEnabled, noLanding, mul, zmmul,
        show Sail.BitVec.extractLsb (0x0262be33 : BitVec 32) 14 12 = (3 : BitVec 3) by decide,
        decodeMul s 3 (Or.inr rfl), ↓reduceIte]
    rfl

end Quic.SetLossTimer.RFC9002.RISCV64

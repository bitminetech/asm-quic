import Expected.QuicSlotRV
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

private theorem decodeReg (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pauseEnabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem decode0 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x6294).run m = .ok (.C_LD (0, c 5, c 5)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode2 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0005b803).run m = .ok (.LOAD (0, r 11, r 16, false, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode6 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x02069893).run m = .ok (.SHIFTIOP (32, r 13, r 17, .SLLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode10 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0208d893).run m = .ok (.SHIFTIOP (32, r 17, r 17, .SRLI)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode14 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0308f463).run m = .ok (.BTYPE (40, r 16, r 17, .BGEU)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode18 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00063803).run m = .ok (.LOAD (0, r 12, r 16, false, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decodeMulLow (m : RAMMachine) :
    (encdec_mul_op_backwards 0).run m = .ok ⟨.Low, .Signed, .Signed⟩ m := rfl

private theorem decode22 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (mul : (currentlyEnabled .Ext_M).run m = .ok true m)
    (zmmul : (currentlyEnabled .Ext_Zmmul).run m = .ok true m) :
    (encdec_backwards 0x030888b3).run m = .ok (.MUL (r 16, r 17, r 17, ⟨.Low, .Signed, .Signed⟩)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, mul, zmmul, decodeMulLow,
    show Sail.BitVec.extractLsb (0x030888b3 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
    ↓reduceIte]
  rfl

private theorem decode26 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00053803).run m = .ok (.LOAD (0, r 10, r 16, false, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode30 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x98c2).run m = .ok (.C_ADD (r 17, r 16)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode32 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x01170833).run m = .ok (.RTYPE (r 17, r 14, r 16, .ADD)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode36 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00086283).run m = .ok (.LOAD (0, r 16, r 5, true, 4)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode40 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x9281).run m = .ok (.C_SRLI (32, c 5)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode42 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00d29663).run m = .ok (.BTYPE (12, r 13, r 5, .BNE)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode46 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00486283).run m = .ok (.LOAD (4, r 16, r 5, true, 4)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode50 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x00029363).run m = .ok (.BTYPE (6, r 0, r 5, .BNE)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode54 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4881).run m = .ok (.C_LI (0, r 17)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode56 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards 0x0117b023).run m = .ok (.STORE (0, r 17, r 15, 8)) m := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode60 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x4501).run m = .ok (.C_LI (0, r 10)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

private theorem decode62 (m : RAMMachine)
    (enabled : (currentlyEnabled .Ext_Zca).run m = .ok true m) :
    (encdec_compressed_backwards 0x8082).run m = .ok (.C_JR (r 1)) m := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeReg,
    pauseEnabled, enabled, ↓reduceIte]
  rfl

theorem code_decodes : DecodeExpected := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro m compressed baseline mul zmmul
  simp only [decodedSites, List.map_cons, List.map_nil, decodeEncoding,
    decode0 m compressed,
    decode2 m baseline,
    decode6 m baseline,
    decode10 m baseline,
    decode14 m baseline,
    decode18 m baseline,
    decode22 m baseline mul zmmul,
    decode26 m baseline,
    decode30 m compressed,
    decode32 m baseline,
    decode36 m baseline,
    decode40 m compressed,
    decode42 m baseline,
    decode46 m baseline,
    decode50 m baseline,
    decode54 m compressed,
    decode56 m baseline,
    decode60 m compressed,
    decode62 m compressed]

end Quic.Slot.RISCV64

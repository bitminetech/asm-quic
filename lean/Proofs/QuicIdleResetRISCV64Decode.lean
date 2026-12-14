import Expected.QuicIdleResetRISCV64
import Proofs.RISCV64StableRAM

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decodedMulOp (s : RAMMachine) :
    (encdec_mul_op_backwards 0).run s = .ok mulLow s := rfl

macro "decode_idle" : tactic => `(tactic|
  (unfold encdec_backwards
   simp (config := {decide := true}) only
     [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled,
      (DecodeFeatures.noLanding (by assumption)), (DecodeFeatures.mul (by assumption)),
      (DecodeFeatures.zmmul (by assumption)),
      show Sail.BitVec.extractLsb (0x02730333 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
      show Sail.BitVec.extractLsb (0x027282b3 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
      decodedMulOp, ↓reduceIte]
   rfl))

private theorem decoded_fc010113 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0xfc010113).run s = .ok (.ITYPE (-64, r 2, r 2, .ADDI)) s := by
  decode_idle

private theorem decoded_00113023 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00113023).run s = .ok (.STORE (0, r 1, r 2, 8)) s := by
  decode_idle

private theorem decoded_00a13423 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00a13423).run s = .ok (.STORE (8, r 10, r 2, 8)) s := by
  decode_idle

private theorem decoded_00b13823 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00b13823).run s = .ok (.STORE (16, r 11, r 2, 8)) s := by
  decode_idle

private theorem decoded_00c13c23 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00c13c23).run s = .ok (.STORE (24, r 12, r 2, 8)) s := by
  decode_idle

private theorem decoded_7ff50693 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x7ff50693).run s = .ok (.ITYPE (2047, r 10, r 13, .ADDI)) s := by
  decode_idle

private theorem decoded_1116b283 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x1116b283).run s = .ok (.LOAD (273, r 13, r 5, false, 8)) s := by
  decode_idle

private theorem decoded_7f853303 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x7f853303).run s = .ok (.LOAD (2040, r 10, r 6, false, 8)) s := by
  decode_idle

private theorem decoded_106253b7 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x106253b7).run s = .ok (.UTYPE (67109, r 7, .LUI)) s := by
  decode_idle

private theorem decoded_dd338393 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0xdd338393).run s = .ok (.ITYPE (-557, r 7, r 7, .ADDI)) s := by
  decode_idle

private theorem decoded_00d39393 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00d39393).run s = .ok (.SHIFTIOP (13, r 7, r 7, .SLLI)) s := by
  decode_idle

private theorem decoded_e3538393 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0xe3538393).run s = .ok (.ITYPE (-459, r 7, r 7, .ADDI)) s := by
  decode_idle

private theorem decoded_7ef38393 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x7ef38393).run s = .ok (.ITYPE (2031, r 7, r 7, .ADDI)) s := by
  decode_idle

private theorem decoded_0063e863 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0063e863).run s = .ok (.BTYPE (16, r 6, r 7, .BLTU)) s := by
  decode_idle

private theorem decoded_3e800393 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x3e800393).run s = .ok (.ITYPE (1000, r 0, r 7, .ADDI)) s := by
  decode_idle

private theorem decoded_02730333 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x02730333).run s = .ok (.MUL (r 7, r 6, r 6, mulLow)) s := by
  decode_idle

private theorem decoded_0080006f (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0080006f).run s = .ok (.JAL (8, r 0)) s := by
  decode_idle

private theorem decoded_fff00313 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0xfff00313).run s = .ok (.ITYPE (-1, r 0, r 6, .ADDI)) s := by
  decode_idle

private theorem decoded_00028863 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00028863).run s = .ok (.BTYPE (16, r 0, r 5, .BEQ)) s := by
  decode_idle

private theorem decoded_00030463 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00030463).run s = .ok (.BTYPE (8, r 0, r 6, .BEQ)) s := by
  decode_idle

private theorem decoded_0062f463 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0062f463).run s = .ok (.BTYPE (8, r 6, r 5, .BGEU)) s := by
  decode_idle

private theorem decoded_00028313 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00028313).run s = .ok (.ITYPE (0, r 5, r 6, .ADDI)) s := by
  decode_idle

private theorem decoded_06030063 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x06030063).run s = .ok (.BTYPE (96, r 0, r 6, .BEQ)) s := by
  decode_idle

private theorem decoded_02613023 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x02613023).run s = .ok (.STORE (32, r 6, r 2, 8)) s := by
  decode_idle

private theorem decoded_00200293 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00200293).run s = .ok (.ITYPE (2, r 0, r 5, .ADDI)) s := by
  decode_idle

private theorem decoded_02513423 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x02513423).run s = .ok (.STORE (40, r 5, r 2, 8)) s := by
  decode_idle

private theorem decoded_02810593 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x02810593).run s = .ok (.ITYPE (40, r 2, r 11, .ADDI)) s := by
  decode_idle

private theorem decoded_03010613 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x03010613).run s = .ok (.ITYPE (48, r 2, r 12, .ADDI)) s := by
  decode_idle

private theorem decoded_cbdff0ef (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0xcadff0ef).run s = .ok (.JAL (-852, r 1)) s := by
  decode_idle

private theorem decoded_02051e63 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x02051e63).run s = .ok (.BTYPE (60, r 0, r 10, .BNE)) s := by
  decode_idle

private theorem decoded_03013303 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x03013303).run s = .ok (.LOAD (48, r 2, r 6, false, 8)) s := by
  decode_idle

private theorem decoded_02013383 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x02013383).run s = .ok (.LOAD (32, r 2, r 7, false, 8)) s := by
  decode_idle

private theorem decoded_006302b3 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x006302b3).run s = .ok (.RTYPE (r 6, r 6, r 5, .ADD)) s := by
  decode_idle

private theorem decoded_0262e663 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0262e663).run s = .ok (.BTYPE (44, r 6, r 5, .BLTU)) s := by
  decode_idle

private theorem decoded_006282b3 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x006282b3).run s = .ok (.RTYPE (r 6, r 5, r 5, .ADD)) s := by
  decode_idle

private theorem decoded_0262e263 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0262e263).run s = .ok (.BTYPE (36, r 6, r 5, .BLTU)) s := by
  decode_idle

private theorem decoded_0072f463 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0072f463).run s = .ok (.BTYPE (8, r 7, r 5, .BGEU)) s := by
  decode_idle

private theorem decoded_00038293 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00038293).run s = .ok (.ITYPE (0, r 7, r 5, .ADDI)) s := by
  decode_idle

private theorem decoded_01013583 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x01013583).run s = .ok (.LOAD (16, r 2, r 11, false, 8)) s := by
  decode_idle

private theorem decoded_0005b303 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0005b303).run s = .ok (.LOAD (0, r 11, r 6, false, 8)) s := by
  decode_idle

private theorem decoded_0062e663 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0062e663).run s = .ok (.BTYPE (12, r 6, r 5, .BLTU)) s := by
  decode_idle

private theorem decoded_00629863 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00629863).run s = .ok (.BTYPE (16, r 6, r 5, .BNE)) s := by
  decode_idle

private theorem decoded_ffe00293 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0xffe00293).run s = .ok (.ITYPE (-2, r 0, r 5, .ADDI)) s := by
  decode_idle

private theorem decoded_fff00293 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0xfff00293).run s = .ok (.ITYPE (-1, r 0, r 5, .ADDI)) s := by
  decode_idle

private theorem decoded_00813503 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00813503).run s = .ok (.LOAD (8, r 2, r 10, false, 8)) s := by
  decode_idle

private theorem decoded_1056b4a3 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x1056b4a3).run s = .ok (.STORE (265, r 5, r 13, 8)) s := by
  decode_idle

private theorem decoded_01813603 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x01813603).run s = .ok (.LOAD (24, r 2, r 12, false, 8)) s := by
  decode_idle

private theorem decoded_00063283 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00063283).run s = .ok (.LOAD (0, r 12, r 5, false, 8)) s := by
  decode_idle

private theorem decoded_04028463 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x04028463).run s = .ok (.BTYPE (72, r 0, r 5, .BEQ)) s := by
  decode_idle

private theorem decoded_0253e263 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x0253e263).run s = .ok (.BTYPE (36, r 5, r 7, .BLTU)) s := by
  decode_idle

private theorem decoded_027282b3 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x027282b3).run s = .ok (.MUL (r 7, r 5, r 5, mulLow)) s := by
  decode_idle

private theorem decoded_1256b4a3 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x1256b4a3).run s = .ok (.STORE (297, r 5, r 13, 8)) s := by
  decode_idle

private theorem decoded_00000513 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00000513).run s = .ok (.ITYPE (0, r 0, r 10, .ADDI)) s := by
  decode_idle

private theorem decoded_00013083 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00013083).run s = .ok (.LOAD (0, r 2, r 1, false, 8)) s := by
  decode_idle

private theorem decoded_04010113 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x04010113).run s = .ok (.ITYPE (64, r 2, r 2, .ADDI)) s := by
  decode_idle

private theorem decoded_00008067 (s : RAMMachine) (feature : DecodeFeatures s) :
    (encdec_backwards 0x00008067).run s = .ok (.JALR (0, r 1, r 0)) s := by
  decode_idle

theorem linked_words_decode : DecodeExpected := by
  refine ⟨by decide +kernel, ?_⟩
  intro s feature row h
  simp only [words, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decoded_fc010113 s feature
  · exact decoded_00113023 s feature
  · exact decoded_00a13423 s feature
  · exact decoded_00b13823 s feature
  · exact decoded_00c13c23 s feature
  · exact decoded_7ff50693 s feature
  · exact decoded_1116b283 s feature
  · exact decoded_7f853303 s feature
  · exact decoded_106253b7 s feature
  · exact decoded_dd338393 s feature
  · exact decoded_00d39393 s feature
  · exact decoded_e3538393 s feature
  · exact decoded_00d39393 s feature
  · exact decoded_7ef38393 s feature
  · exact decoded_0063e863 s feature
  · exact decoded_3e800393 s feature
  · exact decoded_02730333 s feature
  · exact decoded_0080006f s feature
  · exact decoded_fff00313 s feature
  · exact decoded_00028863 s feature
  · exact decoded_00030463 s feature
  · exact decoded_0062f463 s feature
  · exact decoded_00028313 s feature
  · exact decoded_06030063 s feature
  · exact decoded_02613023 s feature
  · exact decoded_00200293 s feature
  · exact decoded_02513423 s feature
  · exact decoded_02810593 s feature
  · exact decoded_03010613 s feature
  · exact decoded_cbdff0ef s feature
  · exact decoded_02051e63 s feature
  · exact decoded_03013303 s feature
  · exact decoded_02013383 s feature
  · exact decoded_006302b3 s feature
  · exact decoded_0262e663 s feature
  · exact decoded_006282b3 s feature
  · exact decoded_0262e263 s feature
  · exact decoded_0072f463 s feature
  · exact decoded_00038293 s feature
  · exact decoded_01013583 s feature
  · exact decoded_0005b303 s feature
  · exact decoded_006282b3 s feature
  · exact decoded_0062e663 s feature
  · exact decoded_fff00313 s feature
  · exact decoded_00629863 s feature
  · exact decoded_ffe00293 s feature
  · exact decoded_0080006f s feature
  · exact decoded_fff00293 s feature
  · exact decoded_00813503 s feature
  · exact decoded_7ff50693 s feature
  · exact decoded_1056b4a3 s feature
  · exact decoded_01813603 s feature
  · exact decoded_00063283 s feature
  · exact decoded_04028463 s feature
  · exact decoded_106253b7 s feature
  · exact decoded_dd338393 s feature
  · exact decoded_00d39393 s feature
  · exact decoded_e3538393 s feature
  · exact decoded_00d39393 s feature
  · exact decoded_7ef38393 s feature
  · exact decoded_0253e263 s feature
  · exact decoded_3e800393 s feature
  · exact decoded_027282b3 s feature
  · exact decoded_01013583 s feature
  · exact decoded_0005b303 s feature
  · exact decoded_006282b3 s feature
  · exact decoded_0062e663 s feature
  · exact decoded_fff00313 s feature
  · exact decoded_00629863 s feature
  · exact decoded_ffe00293 s feature
  · exact decoded_0080006f s feature
  · exact decoded_fff00293 s feature
  · exact decoded_1256b4a3 s feature
  · exact decoded_00000513 s feature
  · exact decoded_00013083 s feature
  · exact decoded_04010113 s feature
  · exact decoded_00008067 s feature

end Quic.IdleReset.RISCV64

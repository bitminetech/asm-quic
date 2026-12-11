import Models.QuicStreamFindRISCV64
import Proofs.RISCV64StableRAM

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

theorem image_matches : instructions.flatMap (fun site => encodingBytes site.2.1) = image .linuxRV := by
  decide +kernel

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem executableFeatures (s : RAMMachine)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
      (currentlyEnabled .Ext_Zmmul).run s = .ok true s := by
  have mul : (currentlyEnabled .Ext_M).run s = .ok true s := by
    simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
    rw [show (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1) = true by decide +kernel]
  refine ⟨mul, ?_⟩
  simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
  rw [show (hartSupports .Ext_Zmmul ||
    (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1)) = true by decide +kernel]

private theorem decodedMulOp (s : RAMMachine) :
    (encdec_mul_op_backwards 0).run s = .ok mulLow s := rfl

private structure Features (s : RAMMachine) : Prop where
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  mul : (currentlyEnabled .Ext_M).run s = .ok true s
  zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s

set_option maxRecDepth 8192 in
macro "decode_full" : tactic => `(tactic|
  (unfold decode encdec_backwards
   simp (config := {decide := true}) only
     [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, (Features.noLanding (by assumption)), (Features.mul (by assumption)), (Features.zmmul (by assumption)),
      show Sail.BitVec.extractLsb (0x02730333 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
      decodedMulOp, ↓reduceIte]
   rfl))

macro "decode_short" : tactic => `(tactic|
  (unfold decode encdec_compressed_backwards
   simp (config := {decide := true}) only
     [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, (Features.compressed (by assumption)), ↓reduceIte]
   rfl))

private theorem decoded0 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x3a053283)).run s = .ok (.LOAD (928, r 10, r 5, false, 8)) s := by
  decode_full

private theorem decoded4 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0005b303)).run s = .ok (.LOAD (0, r 11, r 6, false, 8)) s := by
  decode_full

private theorem decoded8 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x6210)).run s = .ok (.C_LD (0, cr 4, cr 4)) s := by
  decode_short

private theorem decoded10 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x16000393)).run s = .ok (.ITYPE (352, r 0, r 7, .ADDI)) s := by
  decode_full

private theorem decoded14 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x5e7d)).run s = .ok (.C_LI (-1, r 28)) s := by
  decode_short

private theorem decoded16 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x01c30e63)).run s = .ok (.BTYPE (28, r 28, r 6, .BEQ)) s := by
  decode_full

private theorem decoded20 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x02730333)).run s = .ok (.MUL (r 7, r 6, r 6, mulLow)) s := by
  decode_full

private theorem decoded24 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x9316)).run s = .ok (.C_ADD (r 6, r 5)) s := by
  decode_short

private theorem decoded26 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00650eb3)).run s = .ok (.RTYPE (r 6, r 10, r 29, .ADD)) s := by
  decode_full

private theorem decoded30 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x020ebf03)).run s = .ok (.LOAD (32, r 29, r 30, false, 8)) s := by
  decode_full

private theorem decoded34 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00cf0563)).run s = .ok (.BTYPE (10, r 12, r 30, .BEQ)) s := by
  decode_full

private theorem decoded38 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x018eb303)).run s = .ok (.LOAD (24, r 29, r 6, false, 8)) s := by
  decode_full

private theorem decoded42 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0xb7dd)).run s = .ok (.C_J (-13)) s := by
  decode_short

private theorem decoded44 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0066b023)).run s = .ok (.STORE (0, r 6, r 13, 8)) s := by
  decode_full

private theorem decoded48 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x4501)).run s = .ok (.C_LI (0, r 10)) s := by
  decode_short

private theorem decoded50 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x8082)).run s = .ok (.C_JR (r 1)) s := by
  decode_short

theorem linked_words_decode (s : RAMMachine)
    (compression : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    ∀ row ∈ instructions, (decode row.2.1).run s = .ok row.2.2 s := by
  intro row belongs
  obtain ⟨mul, zmmul⟩ := executableFeatures s misa
  have feature : Features s := ⟨compression, landingPads, mul, zmmul⟩
  simp only [instructions, List.mem_cons, List.mem_nil_iff, or_false] at belongs
  rcases belongs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact decoded0 s feature
  · exact decoded4 s feature
  · exact decoded8 s feature
  · exact decoded10 s feature
  · exact decoded14 s feature
  · exact decoded16 s feature
  · exact decoded20 s feature
  · exact decoded24 s feature
  · exact decoded26 s feature
  · exact decoded30 s feature
  · exact decoded34 s feature
  · exact decoded38 s feature
  · exact decoded42 s feature
  · exact decoded44 s feature
  · exact decoded48 s feature
  · exact decoded50 s feature

end Quic.StreamFind.RISCV64

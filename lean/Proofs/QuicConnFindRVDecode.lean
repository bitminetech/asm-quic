import Expected.QuicConnFindRV
import Models.QuicStreamFindRISCV64
import Proofs.RISCV64StableRAM

namespace Quic.ConnFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Profile)
open Registered
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

private abbrev cr : BitVec 3 → cregidx := .Cregidx
open Quic.StreamFind.RISCV64 (Encoding decode mulLow encodingBytes)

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
      show Sail.BitVec.extractLsb (0x03070833 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
      decodedMulOp, ↓reduceIte]
   rfl))

macro "decode_short" : tactic => `(tactic|
  (unfold decode encdec_compressed_backwards
   simp (config := {decide := true}) only
     [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, (Features.compressed (by assumption)), ↓reduceIte]
   rfl))

private theorem decoded0 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x6198)).run s = .ok (.C_LD (0, cr 3, cr 6)) s := by
  decode_short

private theorem decoded2 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x47a1)).run s = .ok (.C_LI (8, r 15)) s := by
  decode_short

private theorem decoded4 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x08f71063)).run s = .ok (.BTYPE (128, r 15, r 14, .BNE)) s := by
  decode_full

private theorem decoded8 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00054703)).run s = .ok (.LOAD (0, r 10, r 14, true, 1)) s := by
  decode_full

private theorem decoded12 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00154783)).run s = .ok (.LOAD (1, r 10, r 15, true, 1)) s := by
  decode_full

private theorem decoded16 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x07a2)).run s = .ok (.C_SLLI (8, r 15)) s := by
  decode_short

private theorem decoded18 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x8f5d)).run s = .ok (.C_OR (cr 6, cr 7)) s := by
  decode_short

private theorem decoded20 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x39863783)).run s = .ok (.LOAD (920, r 12, r 15, false, 8)) s := by
  decode_full

private theorem decoded24 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x06f77663)).run s = .ok (.BTYPE (108, r 15, r 14, .BGEU)) s := by
  decode_full

private theorem decoded28 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x39063783)).run s = .ok (.LOAD (912, r 12, r 15, false, 8)) s := by
  decode_full

private theorem decoded32 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x13b00813)).run s = .ok (.ITYPE (315, r 0, r 16, .ADDI)) s := by
  decode_full

private theorem decoded36 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x03070833)).run s = .ok (.MUL (r 16, r 14, r 16, mulLow)) s := by
  decode_full

private theorem decoded40 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x080e)).run s = .ok (.C_SLLI (3, r 16)) s := by
  decode_short

private theorem decoded42 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x983e)).run s = .ok (.C_ADD (r 16, r 15)) s := by
  decode_short

private theorem decoded44 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x010608b3)).run s = .ok (.RTYPE (r 16, r 12, r 17, .ADD)) s := by
  decode_full

private theorem decoded48 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0048e783)).run s = .ok (.LOAD (4, r 17, r 15, true, 4)) s := by
  decode_full

private theorem decoded52 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0xcba1)).run s = .ok (.C_BEQZ (40, cr 7)) s := by
  decode_short

private theorem decoded54 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00754783)).run s = .ok (.LOAD (7, r 10, r 15, true, 1)) s := by
  decode_full

private theorem decoded58 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00654283)).run s = .ok (.LOAD (6, r 10, r 5, true, 1)) s := by
  decode_full

private theorem decoded62 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x07a2)).run s = .ok (.C_SLLI (8, r 15)) s := by
  decode_short

private theorem decoded64 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0057e7b3)).run s = .ok (.RTYPE (r 5, r 15, r 15, .OR)) s := by
  decode_full

private theorem decoded68 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00554283)).run s = .ok (.LOAD (5, r 10, r 5, true, 1)) s := by
  decode_full

private theorem decoded72 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x07a2)).run s = .ok (.C_SLLI (8, r 15)) s := by
  decode_short

private theorem decoded74 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0057e7b3)).run s = .ok (.RTYPE (r 5, r 15, r 15, .OR)) s := by
  decode_full

private theorem decoded78 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00454283)).run s = .ok (.LOAD (4, r 10, r 5, true, 1)) s := by
  decode_full

private theorem decoded82 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x07a2)).run s = .ok (.C_SLLI (8, r 15)) s := by
  decode_short

private theorem decoded84 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0057e7b3)).run s = .ok (.RTYPE (r 5, r 15, r 15, .OR)) s := by
  decode_full

private theorem decoded88 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00354283)).run s = .ok (.LOAD (3, r 10, r 5, true, 1)) s := by
  decode_full

private theorem decoded92 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x07a2)).run s = .ok (.C_SLLI (8, r 15)) s := by
  decode_short

private theorem decoded94 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0057e7b3)).run s = .ok (.RTYPE (r 5, r 15, r 15, .OR)) s := by
  decode_full

private theorem decoded98 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00254283)).run s = .ok (.LOAD (2, r 10, r 5, true, 1)) s := by
  decode_full

private theorem decoded102 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x07a2)).run s = .ok (.C_SLLI (8, r 15)) s := by
  decode_short

private theorem decoded104 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0057e7b3)).run s = .ok (.RTYPE (r 5, r 15, r 15, .OR)) s := by
  decode_full

private theorem decoded108 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x07c2)).run s = .ok (.C_SLLI (16, r 15)) s := by
  decode_short

private theorem decoded110 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x8fd9)).run s = .ok (.C_OR (cr 7, cr 6)) s := by
  decode_short

private theorem decoded112 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0608b283)).run s = .ok (.LOAD (96, r 17, r 5, false, 8)) s := by
  decode_full

private theorem decoded116 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00579863)).run s = .ok (.BTYPE (16, r 5, r 15, .BNE)) s := by
  decode_full

private theorem decoded120 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0088b283)).run s = .ok (.LOAD (8, r 17, r 5, false, 8)) s := by
  decode_full

private theorem decoded124 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x4315)).run s = .ok (.C_LI (5, r 6)) s := by
  decode_short

private theorem decoded126 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x00628363)).run s = .ok (.BTYPE (6, r 6, r 5, .BEQ)) s := by
  decode_full

private theorem decoded130 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0xa011)).run s = .ok ((.C_J 2)) s := by
  decode_short

private theorem decoded132 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x4801)).run s = .ok (.C_LI (0, r 16)) s := by
  decode_short

private theorem decoded134 (s : RAMMachine) (feature : Features s) :
    (decode (.full 0x0106b023)).run s = .ok (.STORE (0, r 16, r 13, 8)) s := by
  decode_full

private theorem decoded138 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x4501)).run s = .ok (.C_LI (0, r 10)) s := by
  decode_short

private theorem decoded140 (s : RAMMachine) (feature : Features s) :
    (decode (.compressed 0x8082)).run s = .ok (.C_JR (r 1)) s := by
  decode_short

def instructionSites : List (Nat × Encoding × instruction) :=
  [(0, .compressed 0x6198, .C_LD (0, cr 3, cr 6)),
  (2, .compressed 0x47a1, .C_LI (8, r 15)),
  (4, .full 0x08f71063, .BTYPE (128, r 15, r 14, .BNE)),
  (8, .full 0x00054703, .LOAD (0, r 10, r 14, true, 1)),
  (12, .full 0x00154783, .LOAD (1, r 10, r 15, true, 1)),
  (16, .compressed 0x07a2, .C_SLLI (8, r 15)),
  (18, .compressed 0x8f5d, .C_OR (cr 6, cr 7)),
  (20, .full 0x39863783, .LOAD (920, r 12, r 15, false, 8)),
  (24, .full 0x06f77663, .BTYPE (108, r 15, r 14, .BGEU)),
  (28, .full 0x39063783, .LOAD (912, r 12, r 15, false, 8)),
  (32, .full 0x13b00813, .ITYPE (315, r 0, r 16, .ADDI)),
  (36, .full 0x03070833, .MUL (r 16, r 14, r 16, mulLow)),
  (40, .compressed 0x080e, .C_SLLI (3, r 16)),
  (42, .compressed 0x983e, .C_ADD (r 16, r 15)),
  (44, .full 0x010608b3, .RTYPE (r 16, r 12, r 17, .ADD)),
  (48, .full 0x0048e783, .LOAD (4, r 17, r 15, true, 4)),
  (52, .compressed 0xcba1, .C_BEQZ (40, cr 7)),
  (54, .full 0x00754783, .LOAD (7, r 10, r 15, true, 1)),
  (58, .full 0x00654283, .LOAD (6, r 10, r 5, true, 1)),
  (62, .compressed 0x07a2, .C_SLLI (8, r 15)),
  (64, .full 0x0057e7b3, .RTYPE (r 5, r 15, r 15, .OR)),
  (68, .full 0x00554283, .LOAD (5, r 10, r 5, true, 1)),
  (72, .compressed 0x07a2, .C_SLLI (8, r 15)),
  (74, .full 0x0057e7b3, .RTYPE (r 5, r 15, r 15, .OR)),
  (78, .full 0x00454283, .LOAD (4, r 10, r 5, true, 1)),
  (82, .compressed 0x07a2, .C_SLLI (8, r 15)),
  (84, .full 0x0057e7b3, .RTYPE (r 5, r 15, r 15, .OR)),
  (88, .full 0x00354283, .LOAD (3, r 10, r 5, true, 1)),
  (92, .compressed 0x07a2, .C_SLLI (8, r 15)),
  (94, .full 0x0057e7b3, .RTYPE (r 5, r 15, r 15, .OR)),
  (98, .full 0x00254283, .LOAD (2, r 10, r 5, true, 1)),
  (102, .compressed 0x07a2, .C_SLLI (8, r 15)),
  (104, .full 0x0057e7b3, .RTYPE (r 5, r 15, r 15, .OR)),
  (108, .compressed 0x07c2, .C_SLLI (16, r 15)),
  (110, .compressed 0x8fd9, .C_OR (cr 7, cr 6)),
  (112, .full 0x0608b283, .LOAD (96, r 17, r 5, false, 8)),
  (116, .full 0x00579863, .BTYPE (16, r 5, r 15, .BNE)),
  (120, .full 0x0088b283, .LOAD (8, r 17, r 5, false, 8)),
  (124, .compressed 0x4315, .C_LI (5, r 6)),
  (126, .full 0x00628363, .BTYPE (6, r 6, r 5, .BEQ)),
  (130, .compressed 0xa011, (.C_J 2)),
  (132, .compressed 0x4801, .C_LI (0, r 16)),
  (134, .full 0x0106b023, .STORE (0, r 16, r 13, 8)),
  (138, .compressed 0x4501, .C_LI (0, r 10)),
  (140, .compressed 0x8082, .C_JR (r 1))]

theorem instruction_image :
    instructionSites.flatMap (fun row => encodingBytes row.2.1) = image .linuxRV := by
  decide +kernel

theorem instruction_extents :
    instructionSites.map (fun row => (row.1, (encodingBytes row.2.1).length)) = sites .linuxRV := by
  decide +kernel

theorem instruction_decodes (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    ∀ row ∈ instructionSites, (decode row.2.1).run s = .ok row.2.2 s := by
  intro row member
  obtain ⟨mul, zmmul⟩ := executableFeatures s misa
  have feature : Features s := ⟨compressed, noLanding, mul, zmmul⟩
  simp only [instructionSites, List.mem_cons, List.mem_nil_iff, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact decoded0 s feature
  · exact decoded2 s feature
  · exact decoded4 s feature
  · exact decoded8 s feature
  · exact decoded12 s feature
  · exact decoded16 s feature
  · exact decoded18 s feature
  · exact decoded20 s feature
  · exact decoded24 s feature
  · exact decoded28 s feature
  · exact decoded32 s feature
  · exact decoded36 s feature
  · exact decoded40 s feature
  · exact decoded42 s feature
  · exact decoded44 s feature
  · exact decoded48 s feature
  · exact decoded52 s feature
  · exact decoded54 s feature
  · exact decoded58 s feature
  · exact decoded62 s feature
  · exact decoded64 s feature
  · exact decoded68 s feature
  · exact decoded72 s feature
  · exact decoded74 s feature
  · exact decoded78 s feature
  · exact decoded82 s feature
  · exact decoded84 s feature
  · exact decoded88 s feature
  · exact decoded92 s feature
  · exact decoded94 s feature
  · exact decoded98 s feature
  · exact decoded102 s feature
  · exact decoded104 s feature
  · exact decoded108 s feature
  · exact decoded110 s feature
  · exact decoded112 s feature
  · exact decoded116 s feature
  · exact decoded120 s feature
  · exact decoded124 s feature
  · exact decoded126 s feature
  · exact decoded130 s feature
  · exact decoded132 s feature
  · exact decoded134 s feature
  · exact decoded138 s feature
  · exact decoded140 s feature

end Quic.ConnFind.RISCV64

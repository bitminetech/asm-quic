import Expected.QuicCvPutRISCV64
import Proofs.RISCV64LinuxRAM
import Proofs.QuicCvPutRISCV64Plan

noncomputable section
namespace Quic.CvPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : RAMMachine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl
private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : RAMMachine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl
private theorem run_pure {α : Type} (a : α) (m : RAMMachine) :
    (pure a : SailM α).run m = .ok a m := rfl
private theorem run_decode_register (word : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]


set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → regidx := .Regidx
def inst : Nat → instruction
  | 0 => .LOAD (0, r 12, r 5, false, 8)
  | 4 => .ITYPE (154, r 0, r 6, .ADDI)
  | 8 => .BTYPE (308, r 6, r 5, .BLTU)
  | 12 => .ITYPE (24, r 0, r 5, .ADDI)
  | 16 => .STORE (8, r 5, r 12, 8)
  | 20 => .ITYPE (130, r 0, r 5, .ADDI)
  | 24 => .STORE (16, r 5, r 12, 8)
  | 28 => .UTYPE (65793, r 5, .LUI)
  | 32 => .SHIFTIOP (4, r 5, r 5, .SLLI)
  | 36 => .ITYPE (257, r 5, r 5, .ADDI)
  | 40 => .SHIFTIOP (16, r 5, r 5, .SLLI)
  | 44 => .ITYPE (257, r 5, r 5, .ADDI)
  | 48 => .SHIFTIOP (13, r 5, r 5, .SLLI)
  | 52 => .ITYPE (32, r 5, r 5, .ADDI)
  | 56 => .STORE (24, r 5, r 12, 8)
  | 60 => .STORE (32, r 5, r 12, 8)
  | 64 => .STORE (40, r 5, r 12, 8)
  | 68 => .STORE (48, r 5, r 12, 8)
  | 72 => .STORE (56, r 5, r 12, 8)
  | 76 => .STORE (64, r 5, r 12, 8)
  | 80 => .STORE (72, r 5, r 12, 8)
  | 84 => .STORE (80, r 5, r 12, 8)
  | 88 => .UTYPE (354, r 5, .LUI)
  | 92 => .ITYPE (2455, r 5, r 5, .ADDI)
  | 96 => .SHIFTIOP (12, r 5, r 5, .SLLI)
  | 100 => .ITYPE (393, r 5, r 5, .ADDI)
  | 104 => .SHIFTIOP (17, r 5, r 5, .SLLI)
  | 108 => .ITYPE (1333, r 5, r 5, .ADDI)
  | 112 => .SHIFTIOP (12, r 5, r 5, .SLLI)
  | 116 => .ITYPE (3156, r 5, r 5, .ADDI)
  | 120 => .STORE (88, r 5, r 12, 8)
  | 124 => .LOAD (0, r 10, r 10, false, 8)
  | 128 => .BTYPE (36, r 0, r 10, .BEQ)
  | 132 => .UTYPE (265805, r 5, .LUI)
  | 136 => .ITYPE (2797, r 5, r 5, .ADDI)
  | 140 => .SHIFTIOP (14, r 5, r 5, .SLLI)
  | 144 => .ITYPE (2355, r 5, r 5, .ADDI)
  | 148 => .SHIFTIOP (12, r 5, r 5, .SLLI)
  | 152 => .ITYPE (2969, r 5, r 5, .ADDI)
  | 156 => .SHIFTIOP (5, r 5, r 5, .SLLI)
  | 160 => .JAL (32, r 0)
  | 164 => .UTYPE (265870, r 5, .LUI)
  | 168 => .ITYPE (3275, r 5, r 5, .ADDI)
  | 172 => .SHIFTIOP (13, r 5, r 5, .SLLI)
  | 176 => .ITYPE (2651, r 5, r 5, .ADDI)
  | 180 => .SHIFTIOP (13, r 5, r 5, .SLLI)
  | 184 => .ITYPE (793, r 5, r 5, .ADDI)
  | 188 => .SHIFTIOP (5, r 5, r 5, .SLLI)
  | 192 => .STORE (96, r 5, r 12, 8)
  | 196 => .UTYPE (3181, r 5, .LUI)
  | 200 => .ITYPE (717, r 5, r 5, .ADDI)
  | 204 => .SHIFTIOP (13, r 5, r 5, .SLLI)
  | 208 => .ITYPE (2653, r 5, r 5, .ADDI)
  | 212 => .SHIFTIOP (13, r 5, r 5, .SLLI)
  | 216 => .ITYPE (915, r 5, r 5, .ADDI)
  | 220 => .SHIFTIOP (13, r 5, r 5, .SLLI)
  | 224 => .ITYPE (1347, r 5, r 5, .ADDI)
  | 228 => .STORE (104, r 5, r 12, 8)
  | 232 => .UTYPE (13109, r 5, .LUI)
  | 236 => .ITYPE (2963, r 5, r 5, .ADDI)
  | 240 => .SHIFTIOP (12, r 5, r 5, .SLLI)
  | 244 => .ITYPE (683, r 5, r 5, .ADDI)
  | 248 => .SHIFTIOP (13, r 5, r 5, .SLLI)
  | 252 => .ITYPE (1623, r 5, r 5, .ADDI)
  | 256 => .SHIFTIOP (12, r 5, r 5, .SLLI)
  | 260 => .ITYPE (1121, r 5, r 5, .ADDI)
  | 264 => .STORE (112, r 5, r 12, 8)
  | 268 => .ITYPE (121, r 0, r 5, .ADDI)
  | 272 => .STORE (120, r 5, r 12, 1)
  | 276 => .STORE (121, r 0, r 12, 1)
  | 280 => .ITYPE (122, r 12, r 12, .ADDI)
  | 284 => .ITYPE (32, r 11, r 6, .ADDI)
  | 288 => .LOAD (0, r 11, r 5, true, 1)
  | 292 => .STORE (0, r 5, r 12, 1)
  | 296 => .ITYPE (1, r 11, r 11, .ADDI)
  | 300 => .ITYPE (1, r 12, r 12, .ADDI)
  | 304 => .BTYPE (8176, r 6, r 11, .BNE)
  | 308 => .ITYPE (0, r 0, r 10, .ADDI)
  | 312 => .JALR (0, r 1, r 0)
  | 316 => .ITYPE (1, r 0, r 10, .ADDI)
  | 320 => .JALR (0, r 1, r 0)
  | _ => .JALR (0, r 1, r 0)

theorem sites_literal : offsets = [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144, 148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 204, 208, 212, 216, 220, 224, 228, 232, 236, 240, 244, 248, 252, 256, 260, 264, 268, 272, 276, 280, 284, 288, 292, 296, 300, 304, 308, 312, 316, 320] := by decide

theorem decode_image (m : RAMMachine) (offset : Nat) (inImage : offset ∈ offsets)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (encdec_backwards (halfword (offset+2) ++ halfword offset)).run m = .ok (inst offset) m := by
  simp only [sites_literal, List.mem_cons, List.not_mem_nil, or_false] at inImage
  rcases inImage with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, encdec_bop_backwards, ↓reduceIte]
     rfl)

end Quic.CvPut.RISCV64

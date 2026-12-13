import Expected.QuicStreamReadRISCV64
import Proofs.RISCV64StableRAM
import Proofs.QuicStreamReadGeometry

noncomputable section
namespace Quic.StreamRead.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def rvReg (n : Nat) : regidx := .Regidx (BitVec.ofNat 5 n)

def decodedAt : Nat → Nat × instruction
  | 0 => (2, .LOAD (16, rvReg 13, rvReg 15, false, 8))
  | 2 => (4, .LOAD (8, rvReg 13, rvReg 5, false, 8))
  | 6 => (4, .BTYPE (178, rvReg 15, rvReg 5, .BLTU))
  | 10 => (4, .RTYPE (rvReg 15, rvReg 5, rvReg 5, .SUB))
  | 14 => (4, .LOAD (8, rvReg 12, rvReg 16, false, 8))
  | 18 => (4, .BTYPE (166, rvReg 16, rvReg 5, .BLTU))
  | 22 => (4, .BTYPE (166, rvReg 0, rvReg 16, .BEQ))
  | 26 => (2, .RTYPE (rvReg 15, rvReg 14, rvReg 14, .ADD))
  | 28 => (2, .LOAD (0, rvReg 12, rvReg 15, false, 8))
  | 30 => (2, .LOAD (0, rvReg 13, rvReg 13, false, 8))
  | 32 => (4, .LOAD (96, rvReg 10, rvReg 5, false, 8))
  | 36 => (4, .SHIFTIOP (62, rvReg 5, rvReg 6, .SRLI))
  | 40 => (4, .BTYPE (140, rvReg 0, rvReg 6, .BNE))
  | 44 => (4, .BTYPE (136, rvReg 15, rvReg 5, .BLTU))
  | 48 => (4, .RTYPE (rvReg 15, rvReg 5, rvReg 5, .SUB))
  | 52 => (4, .BTYPE (128, rvReg 16, rvReg 5, .BLTU))
  | 56 => (4, .LOAD (88, rvReg 10, rvReg 6, false, 8))
  | 60 => (4, .BTYPE (120, rvReg 6, rvReg 15, .BLTU))
  | 64 => (4, .RTYPE (rvReg 6, rvReg 15, rvReg 15, .SUB))
  | 68 => (2, .RTYPE (rvReg 15, rvReg 5, rvReg 5, .ADD))
  | 70 => (4, .BTYPE (110, rvReg 5, rvReg 13, .BLTU))
  | 74 => (2, .ITYPE (16, rvReg 0, rvReg 6, .ADDI))
  | 76 => (4, .BTYPE (104, rvReg 6, rvReg 13, .BLTU))
  | 80 => (4, .RTYPE (rvReg 6, rvReg 13, rvReg 13, .SUB))
  | 84 => (4, .LOAD (72, rvReg 10, rvReg 17, false, 8))
  | 88 => (2, .RTYPE (rvReg 5, rvReg 0, rvReg 10, .ADD))
  | 90 => (4, .BTYPE (88, rvReg 0, rvReg 17, .BEQ))
  | 94 => (4, .ITYPE (7, rvReg 17, rvReg 5, .ANDI))
  | 98 => (4, .BTYPE (82, rvReg 0, rvReg 5, .BNE))
  | 102 => (4, .BTYPE (78, rvReg 17, rvReg 13, .BLTU))
  | 106 => (4, .RTYPE (rvReg 17, rvReg 13, rvReg 5, .SUB))
  | 110 => (4, .RTYPE (rvReg 17, rvReg 11, rvReg 6, .ADD))
  | 114 => (4, .LOAD (8, rvReg 6, rvReg 12, false, 8))
  | 118 => (2, .BTYPE (62, rvReg 0, rvReg 12, .BEQ))
  | 120 => (4, .BTYPE (60, rvReg 12, rvReg 5, .BLTU))
  | 124 => (4, .BTYPE (56, rvReg 12, rvReg 10, .BLTU))
  | 128 => (2, .RTYPE (rvReg 12, rvReg 10, rvReg 10, .SUB))
  | 130 => (4, .LOAD (0, rvReg 6, rvReg 17, false, 8))
  | 134 => (4, .BTYPE (40, rvReg 12, rvReg 15, .BGEU))
  | 138 => (4, .BTYPE ((-48), rvReg 0, rvReg 16, .BEQ))
  | 142 => (2, .ITYPE (16, rvReg 6, rvReg 6, .ADDI))
  | 144 => (2, .RTYPE (rvReg 15, rvReg 6, rvReg 6, .ADD))
  | 146 => (2, .RTYPE (rvReg 15, rvReg 12, rvReg 12, .SUB))
  | 148 => (4, .LOAD (0, rvReg 6, rvReg 5, true, 1))
  | 152 => (4, .STORE (0, rvReg 5, rvReg 14, 1))
  | 156 => (2, .ITYPE (1, rvReg 6, rvReg 6, .ADDI))
  | 158 => (2, .ITYPE (1, rvReg 14, rvReg 14, .ADDI))
  | 160 => (2, .ITYPE ((-1), rvReg 16, rvReg 16, .ADDI))
  | 162 => (4, .BTYPE (8, rvReg 0, rvReg 16, .BEQ))
  | 166 => (2, .ITYPE ((-1), rvReg 12, rvReg 12, .ADDI))
  | 168 => (2, .BTYPE ((-20), rvReg 0, rvReg 12, .BNE))
  | 170 => (2, .ITYPE (0, rvReg 0, rvReg 15, .ADDI))
  | 172 => (2, .JAL ((-82), rvReg 0))
  | 174 => (2, .RTYPE (rvReg 12, rvReg 15, rvReg 15, .SUB))
  | 176 => (2, .JAL ((-86), rvReg 0))
  | 178 => (2, .BTYPE (10, rvReg 0, rvReg 10, .BEQ))
  | 180 => (2, .ITYPE (2, rvReg 0, rvReg 10, .ADDI))
  | 182 => (2, .JALR (0, rvReg 1, rvReg 0))
  | 184 => (2, .ITYPE (1, rvReg 0, rvReg 10, .ADDI))
  | 186 => (2, .JALR (0, rvReg 1, rvReg 0))
  | 188 => (2, .ITYPE (0, rvReg 0, rvReg 10, .ADDI))
  | 190 => (2, .JALR (0, rvReg 1, rvReg 0))
  | _ => (0, .ITYPE (0, rvReg 0, rvReg 0, .ADDI))

private theorem run_decode_register (w : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards w).run m = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) m := rfl

private theorem pause_enabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem decode_image (m : RAMMachine) (i : Nat) (site : i ∈ offsets)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt i).run m = .ok (decodedAt i) m := by
  simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)]
           | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, ↓reduceIte]
     first | rfl | congr 2 <;> decide +kernel)

theorem decode_fetched {l : Load .linuxRV} {s : Guest} (entry : Loaded l s)
    {m : RAMMachine} (frame : ProtectedFrame s.footprint s.machine m) (i : Nat) (site : i ∈ offsets)
    (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (aligned : Sail.BitVec.access (address l.actualEntry i) 0 = 0#1) :
    fetchDecode.run m = .ok (some (decodedAt i)) m := by
  have fetched := fetch_from_mapping (address l.actualEntry i) (halfword i) (halfword (i+2))
    pc aligned (zca_of_frame frame entry.misa)
    (initialFetchGranules_to_fetchGranules (entry.fetchGrant m frame i site))
  have dec := decode_image m i site (zca_of_frame frame entry.misa)
    (landing_disabled_of_frame frame entry.misa entry.senvcfg entry.menvcfg entry.user)
  have mapped : (some <$> decodeAt i).run m = .ok (some (decodedAt i)) m := by
    simp only [run_map, dec]
  rw [← mapped]
  unfold fetchDecode decodeAt
  rw [run_bind, fetched]
  by_cases h : isRVC (halfword i) = true
  · simp only [h, if_true, run_map, run_bind]
    cases (encdec_compressed_backwards (halfword i)).run m <;> rfl
  · simp only [h, Bool.false_eq_true, if_false, run_map, run_bind]
    cases (encdec_backwards (halfword (i + 2) ++ halfword i)).run m <;> rfl

end Quic.StreamRead.RISCV64

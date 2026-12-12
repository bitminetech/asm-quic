import Expected.QuicCryptoUnackedRISCV64Baseline
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def decodedAt : Nat → Nat × instruction
  | 0 => (2, .LOAD (0, r 11, r 13, false, 8))
  | 2 => (2, .LOAD (8, r 11, r 14, false, 8))
  | 4 => (2, .RTYPE (r 10, r 13, r 13, .ADD))
  | 6 => (4, .ITYPE (496, r 0, r 15, .ADDI))
  | 10 => (4, .MUL (r 15, r 14, r 15, ⟨.Low, .Signed, .Signed⟩))
  | 14 => (2, .RTYPE (r 13, r 15, r 15, .ADD))
  | 16 => (4, .LOAD (728, r 15, r 15, false, 8))
  | 20 => (2, .UTYPE (1, r 5, .LUI))
  | 22 => (4, .ITYPE ((-1904), r 5, r 5, .ADDI))
  | 26 => (2, .RTYPE (r 5, r 13, r 13, .ADD))
  | 28 => (4, .LOAD (24, r 13, r 16, false, 8))
  | 32 => (4, .BTYPE (110, r 0, r 16, .BEQ))
  | 36 => (4, .LOAD (0, r 13, r 17, false, 8))
  | 40 => (2, .RTYPE (r 10, r 17, r 17, .ADD))
  | 42 => (4, .LOAD (8, r 13, r 5, false, 8))
  | 46 => (2, .SHIFTIOP (7, r 5, r 5, .SLLI))
  | 48 => (2, .RTYPE (r 17, r 5, r 5, .ADD))
  | 50 => (4, .LOAD (16, r 13, r 6, false, 8))
  | 54 => (2, .SHIFTIOP (7, r 6, r 6, .SLLI))
  | 56 => (2, .RTYPE (r 17, r 6, r 6, .ADD))
  | 58 => (4, .LOAD (19, r 6, r 7, true, 1))
  | 62 => (4, .ITYPE (1, r 7, r 7, .ANDI))
  | 66 => (4, .BTYPE (60, r 0, r 7, .BEQ))
  | 70 => (4, .LOAD (18, r 6, r 7, true, 1))
  | 74 => (4, .BTYPE (52, r 14, r 7, .BNE))
  | 78 => (4, .LOAD (20, r 6, r 7, true, 1))
  | 82 => (4, .ITYPE (24, r 6, r 13, .ADDI))
  | 86 => (4, .BTYPE (40, r 0, r 7, .BEQ))
  | 90 => (4, .LOAD (0, r 13, r 11, true, 1))
  | 94 => (2, .ITYPE (1, r 0, r 10, .ADDI))
  | 96 => (4, .BTYPE (24, r 10, r 11, .BNE))
  | 100 => (2, .LOAD (8, r 13, r 11, false, 8))
  | 102 => (2, .SHIFTIOP (16, r 11, r 11, .SLLI))
  | 104 => (2, .SHIFTIOP (16, r 11, r 11, .SRLI))
  | 106 => (4, .RTYPE (r 15, r 11, r 10, .SLTU))
  | 110 => (4, .RTYPE (r 10, r 0, r 10, .SUB))
  | 114 => (2, .RTYPE (r 15, r 11, r 11, .XOR))
  | 116 => (2, .RTYPE (r 10, r 11, r 11, .AND))
  | 118 => (2, .RTYPE (r 11, r 15, r 15, .XOR))
  | 120 => (2, .ITYPE (16, r 13, r 13, .ADDI))
  | 122 => (2, .ITYPE ((-1), r 7, r 7, .ADDI))
  | 124 => (2, .JAL ((-38), r 0))
  | 126 => (4, .ITYPE (128, r 6, r 6, .ADDI))
  | 130 => (4, .BTYPE (6, r 5, r 6, .BNE))
  | 134 => (2, .RTYPE (r 17, r 0, r 6, .ADD))
  | 136 => (2, .ITYPE ((-1), r 16, r 16, .ADDI))
  | 138 => (4, .BTYPE ((-80), r 0, r 16, .BNE))
  | 142 => (2, .STORE (0, r 15, r 12, 8))
  | 144 => (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 146 => (2, .JALR (0, r 1, r 0))
  | _ => (0, .ITYPE (0, r 0, r 0, .ADDI))

private theorem run_decode_register (w : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards w).run m = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) m := rfl

private theorem pause_enabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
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

private theorem decodeMUL (m : RAMMachine) :
    (encdec_mul_op_backwards 0).run m = .ok ⟨.Low, .Signed, .Signed⟩ m := rfl

theorem decode_image (m : RAMMachine) (i : Nat) (site : i ∈ sites)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (misa : m.regs.get? .misa = some 0x800000000014112d#64) :
    (decodeAt i).run m = .ok (decodedAt i) m := by
  obtain ⟨mul, zmmul⟩ := executableFeatures m misa
  simp only [sites, rvSites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)]
           | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, mul, zmmul,
         show Sail.BitVec.extractLsb (halfword (10 + 2) ++ halfword 10) 14 12 = (0 : BitVec 3) by decide,
         decodeMUL, ↓reduceIte]
     first | rfl
           | rw [show Sail.BitVec.extractLsb (halfword (86 + 2) ++ halfword 86) 14 12 = (0 : BitVec 3) by decide]; rfl
           | rw [show Sail.BitVec.extractLsb (halfword (138 + 2) ++ halfword 138) 14 12 = (1 : BitVec 3) by decide]; rfl)

theorem decode_fetched {l : Load .linuxRV} {s : Guest} (entry : Loaded l s)
    {m : RAMMachine} (frame : ProtectedFrame s.footprint s.machine m) (i : Nat) (site : i ∈ sites)
    (pc : m.regs.get? .PC = some (Quic.CryptoUnacked.address l.actualEntry i))
    (aligned : Sail.BitVec.access (Quic.CryptoUnacked.address l.actualEntry i) 0 = 0#1) :
    fetchDecode.run m = .ok (some (decodedAt i)) m := by
  have fetched := fetch_from_mapping (Quic.CryptoUnacked.address l.actualEntry i) (halfword i) (halfword (i+2))
    pc aligned (zca_of_frame frame entry.misa)
    (initialFetchGranules_to_fetchGranules (entry.fetch m frame i site))
  have misa := (frame.1 .misa (by simp [ScratchRegister])).symm.trans entry.misa
  have dec := decode_image m i site (zca_of_frame frame entry.misa)
    (landing_disabled_of_frame frame entry.misa entry.supervisor entry.machineConfig entry.mode) misa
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


end Quic.CryptoUnacked.RISCV64

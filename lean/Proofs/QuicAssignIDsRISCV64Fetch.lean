import Proofs.RISCV64ResidentWord
import Expected.QuicAssignIDsRISCV64Baseline
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def decodedAt : Nat → Nat × instruction
  | 0 => (2, .LOAD (0, r 11, r 11, false, 8))
  | 2 => (2, .RTYPE (r 10, r 11, r 11, .ADD))
  | 4 => (4, .LOAD (928, r 10, r 12, false, 8))
  | 8 => (2, .RTYPE (r 10, r 12, r 12, .ADD))
  | 10 => (2, .LOAD (16, r 11, r 15, false, 8))
  | 12 => (2, .ITYPE (1, r 0, r 5, .ADDI))
  | 14 => (2, .SHIFTIOP (11, r 5, r 5, .SLLI))
  | 16 => (2, .RTYPE (r 5, r 11, r 11, .ADD))
  | 18 => (2, .LOAD (104, r 11, r 13, false, 8))
  | 20 => (2, .LOAD (32, r 11, r 14, false, 8))
  | 22 => (4, .ITYPE (352, r 0, r 17, .ADDI))
  | 26 => (2, .ITYPE (-1, r 0, r 7, .ADDI))
  | 28 => (4, .BTYPE (56, r 14, r 13, .BGEU))
  | 32 => (4, .LOAD (136, r 11, r 16, false, 8))
  | 36 => (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 38 => (4, .BTYPE (26, r 7, r 16, .BEQ))
  | 42 => (4, .MUL (r 17, r 16, r 5, ⟨.Low, .Signed, .Signed⟩))
  | 46 => (2, .RTYPE (r 12, r 5, r 5, .ADD))
  | 48 => (4, .LOAD (32, r 5, r 6, false, 8))
  | 52 => (4, .BTYPE (6, r 7, r 6, .BNE))
  | 56 => (2, .RTYPE (r 5, r 0, r 10, .ADD))
  | 58 => (4, .LOAD (24, r 5, r 16, false, 8))
  | 62 => (2, .JAL (-24, r 0))
  | 64 => (2, .BTYPE (20, r 0, r 10, .BEQ))
  | 66 => (4, .SHIFTIOP (2, r 13, r 5, .SLLI))
  | 70 => (4, .RTYPE (r 15, r 5, r 5, .OR))
  | 74 => (4, .STORE (32, r 5, r 10, 8))
  | 78 => (2, .ITYPE (1, r 13, r 13, .ADDI))
  | 80 => (2, .STORE (104, r 13, r 11, 8))
  | 82 => (2, .JAL (-54, r 0))
  | 84 => (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 86 => (2, .JALR (0, r 1, r 0))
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
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)]
           | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, mul, zmmul,
         show Sail.BitVec.extractLsb (halfword (42 + 2) ++ halfword 42) 14 12 = (0 : BitVec 3) by decide,
         decodeMUL, ↓reduceIte]
     rfl)

theorem decode_fetched {l : Load .linuxRV} {s : Guest} (entry : Loaded l s)
    {m : RAMMachine} (frame : ResidentFrame s.footprint s.machine m) (i : Nat) (site : i ∈ sites)
    (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (aligned : Sail.BitVec.access (address l.actualEntry i) 0 = 0#1) :
    fetchDecode.run m = .ok (some (decodedAt i)) m := by
  have fetched := fetch_from_mapping (address l.actualEntry i) (halfword i) (halfword (i+2))
    pc aligned (zca_of_frame frame.protectedFrame entry.misa)
    (initialFetchGranules_to_fetchGranules (entry.fetch m frame i site))
  have misa := (frame.1 .misa (by simp [ScratchRegister])).symm.trans entry.misa
  have dec := decode_image m i site (zca_of_frame frame.protectedFrame entry.misa)
    (landing_disabled_of_frame frame.protectedFrame entry.misa entry.supervisor entry.machineConfig entry.mode) misa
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


end Quic.AssignIDs.RISCV64

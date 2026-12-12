import Expected.QuicStreamCreditRISCV64Baseline
import Proofs.RISCV64WordRAM
import Proofs.QuicStreamCreditArithmetic
import Proofs.QuicStreamCreditBaseline

noncomputable section
namespace Quic.StreamCredit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

def decodedAt : Nat → Nat × instruction
  | 0 => (2, .ITYPE (-1, r 0, r 17, .ADDI))
  | 2 => (4, .SHIFTIOP (2, r 17, r 13, .SRLI))
  | 6 => (4, .LOAD (48, r 12, r 5, false, 8))
  | 10 => (4, .ITYPE (256, r 5, r 6, .ANDI))
  | 14 => (4, .BTYPE (62, r 0, r 6, .BNE))
  | 18 => (4, .LOAD (328, r 12, r 6, false, 8))
  | 22 => (4, .BTYPE (54, r 17, r 6, .BNE))
  | 26 => (4, .LOAD (112, r 10, r 6, false, 8))
  | 30 => (4, .LOAD (312, r 12, r 7, false, 8))
  | 34 => (4, .LOAD (336, r 12, r 14, false, 8))
  | 38 => (4, .RTYPE (r 7, r 14, r 15, .SUB))
  | 42 => (4, .SHIFTIOP (1, r 6, r 16, .SRLI))
  | 46 => (4, .BTYPE (30, r 15, r 16, .BLTU))
  | 50 => (2, .RTYPE (r 6, r 7, r 7, .ADD))
  | 52 => (4, .BTYPE (6, r 7, r 13, .BGEU))
  | 56 => (2, .RTYPE (r 13, r 0, r 7, .ADD))
  | 58 => (4, .BTYPE (18, r 7, r 14, .BGEU))
  | 62 => (4, .STORE (336, r 7, r 12, 8))
  | 66 => (2, .UTYPE (1, r 17, .LUI))
  | 68 => (4, .RTYPE (r 17, r 5, r 5, .OR))
  | 72 => (4, .STORE (48, r 5, r 12, 8))
  | 76 => (4, .LOAD (104, r 10, r 6, false, 8))
  | 80 => (4, .ITYPE (2040, r 11, r 17, .ADDI))
  | 84 => (4, .LOAD (104, r 17, r 7, false, 8))
  | 88 => (4, .LOAD (88, r 17, r 14, false, 8))
  | 92 => (4, .RTYPE (r 7, r 14, r 15, .SUB))
  | 96 => (4, .SHIFTIOP (1, r 6, r 16, .SRLI))
  | 100 => (4, .BTYPE (32, r 15, r 16, .BLTU))
  | 104 => (2, .RTYPE (r 6, r 7, r 7, .ADD))
  | 106 => (4, .BTYPE (6, r 7, r 13, .BGEU))
  | 110 => (2, .RTYPE (r 13, r 0, r 7, .ADD))
  | 112 => (4, .BTYPE (20, r 7, r 14, .BGEU))
  | 116 => (4, .STORE (88, r 7, r 17, 8))
  | 120 => (4, .LOAD (72, r 11, r 5, false, 8))
  | 124 => (4, .ITYPE (128, r 5, r 5, .ORI))
  | 128 => (4, .STORE (72, r 5, r 11, 8))
  | 132 => (2, .ITYPE (0, r 0, r 10, .ADDI))
  | 134 => (2, .JALR (0, r 1, r 0))
  | _ => (0, .ITYPE (0, r 0, r 0, .ADDI))

private theorem run_decode_register (w : BitVec 5) (m : RAMMachine) :
    (encdec_reg_backwards w).run m = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) m := rfl

private theorem pause_enabled (m : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem decode_image (m : RAMMachine) (i : Nat) (site : i ∈ sites)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decodeAt i).run m = .ok (decodedAt i) m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at site
  rcases site with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold decodeAt
     first | rw [if_pos (by decide : isRVC (halfword _) = true)]
           | rw [if_neg (by decide : ¬ isRVC (halfword _) = true)]
     first | unfold encdec_compressed_backwards | unfold encdec_backwards
     simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
       pause_enabled, compressed, landingPads, ↓reduceIte]
     rfl)

theorem decode_fetched {l : Load .linuxRV} {s : Guest} (entry : Loaded l s)
    {m : RAMMachine} (frame : ProtectedFrame s.footprint s.machine m) (i : Nat) (site : i ∈ sites)
    (pc : m.regs.get? .PC = some (address l.actualEntry i))
    (aligned : Sail.BitVec.access (address l.actualEntry i) 0 = 0#1) :
    fetchDecode.run m = .ok (some (decodedAt i)) m := by
  have fetched := fetch_from_mapping (address l.actualEntry i) (halfword i) (halfword (i+2))
    pc aligned (zca_of_frame frame entry.misa)
    (initialFetchGranules_to_fetchGranules (entry.fetch m frame i site))
  have dec := decode_image m i site (zca_of_frame frame entry.misa)
    (landing_disabled_of_frame frame entry.misa entry.supervisor entry.machineConfig entry.mode)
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

theorem execute_deterministic {a b c : RAMMachine} {es fs : List Access}
    (left : Executes es a b) (right : Executes fs a c)
    (lend : b.regs.get? .PC = some ret) (rend : c.regs.get? .PC = some ret)
    (loutside : ∀ e ∈ es, e.pc ≠ ret) (routside : ∀ e ∈ fs, e.pc ≠ ret) :
    es = fs ∧ b = c := by
  induction left generalizing c fs with
  | stop =>
    cases right with
    | stop => exact ⟨rfl, rfl⟩
    | next pc _ _ => exact False.elim (routside _ (by simp) (Option.some.inj (pc.symm.trans lend)))
  | next pc step tail ih =>
    cases right with
    | stop => exact False.elim (loutside _ (by simp) (Option.some.inj (pc.symm.trans rend)))
    | next pc' step' tail' =>
      obtain ⟨same, rfl⟩ := EStateM.Result.ok.inj (step.symm.trans step')
      cases Option.some.inj same
      obtain ⟨rfl, rfl⟩ := ih tail' lend rend
        (fun e h => loutside e (List.mem_cons_of_mem _ h))
        (fun e h => routside e (List.mem_cons_of_mem _ h))
      exact ⟨rfl, rfl⟩

end Quic.StreamCredit.RISCV64

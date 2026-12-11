import Proofs.QuicCrxTouchesRISCV64Decode
import Proofs.RISCV64LinuxRAM
import Models.RISCV64StableRAM

noncomputable section
namespace Quic.CrxTouches.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def fetchDecode : SailM (Option (Nat × instruction)) := do
  match ← fetch () with
  | .F_RVC word => return some (2, expand (← encdec_compressed_backwards word))
  | .F_Base word => return some (4, expand (← encdec_backwards word))
  | _ => return none

def executeExpanded : instruction → SailM ExecutionResult
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, .ADDI) => execute_ITYPE imm src dst .ADDI
  | .BTYPE (off, rhs, lhs, .BLTU) => execute_BTYPE off rhs lhs .BLTU
  | .BTYPE (off, rhs, lhs, .BEQ) => execute_BTYPE off rhs lhs .BEQ
  | .JALR (off, src, dst) => execute_JALR off src dst
  | _ => pure (.Illegal_Instruction ())

def retire : SailM Bool := retireFetched (fun instr => executeExpanded (expand instr))

theorem fetch_decode (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (offset : Nat)
    (inside : offset ∈ sites) (atPC : m.regs.get? .PC = some pc)
    (aligned : Sail.BitVec.access pc 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (granules : InitialFetchGranules mapping m pc (halfword offset) (halfword (offset + 2))) :
    fetchDecode.run m = .ok (expandedAt offset) m := by
  have fetched := fetch_from_mapping pc (halfword offset) (halfword (offset + 2))
    atPC aligned compressed ⟨granules.word, granules.low, granules.upper⟩
  have decoded := decode_image m offset inside compressed landingPads
  have existsInstruction : some (expandedAt offset).get! = expandedAt offset := by
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold fetchDecode
  rw [run_bind, fetched, ← existsInstruction]
  have lifted : ((some <$> decodeAt offset).run m) = .ok (some (expandedAt offset).get!) m := by
    simp only [run_map, decoded]
  rw [← lifted]
  unfold decodeAt
  by_cases hc : isRVC (halfword offset) = true
  · simp only [hc, if_pos, run_map, run_bind]
    cases (encdec_compressed_backwards (halfword offset)).run m <;> rfl
  · simp only [hc, Bool.false_eq_true, if_false, run_map, run_bind]
    cases (encdec_backwards (halfword (offset + 2) ++ halfword offset)).run m <;> rfl

theorem retire_of_fetchDecode (m after : RAMMachine) (pc next : Address) (width : Nat)
    (instr : instruction) (atPC : m.regs.get? .PC = some pc)
    (decoded : fetchDecode.run m = .ok (some (width, instr)) m)
    (effect : (executeExpanded instr).run (put m .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    retire.run m = .ok true (put after .PC next) := by
  unfold fetchDecode at decoded
  unfold retire retireFetched
  rw [run_bind] at decoded ⊢
  cases hfetch : (fetch ()).run m with
  | error => simp [hfetch] at decoded
  | ok result mid =>
    cases result <;> simp only [hfetch, run_bind, run_pure] at decoded ⊢
    case F_Base word =>
      cases h : (encdec_backwards word).run mid <;> simp only [h] at decoded ⊢
      case error => contradiction
      case ok =>
        simp only [EStateM.Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at decoded
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := decoded
        exact retire_decoded (fun instr => executeExpanded (expand instr)) _ _ _ _ atPC effect atNext
    case F_RVC word =>
      cases h : (encdec_compressed_backwards word).run mid <;> simp only [h] at decoded ⊢
      case error => contradiction
      case ok =>
        simp only [EStateM.Result.ok.injEq, Option.some.injEq, Prod.mk.injEq] at decoded
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := decoded
        exact retire_decoded (fun instr => executeExpanded (expand instr)) _ _ _ _ atPC effect atNext
    all_goals
      have h := congrArg (fun x => match x with | .ok v _ => v.isSome | .error _ _ => false) decoded
      cases h

end Quic.CrxTouches.RISCV64

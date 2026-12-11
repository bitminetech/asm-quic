import Expected.QuicRangeInsertRISCV64Read
import Proofs.QuicRangeInsertRISCV64Fetch

noncomputable section
namespace Quic.RangeInsert.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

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

set_option linter.unusedSimpArgs false in
theorem read : ReadExpected := by
  intro mapping m pc pointer offset width src dst off srcType dstType site atPC aligned compressed
    landing grant s head unmasked flags ram alignWord
  have hoff : offset = 0 ∨ offset = 2 ∨ offset = 24 ∨ offset = 42 ∨ offset = 46 := by
    unfold readSite at site
    split at site <;> first | contradiction | omega
  rcases hoff with rfl | rfl | rfl | rfl | rfl <;>
    simp only [readSite, Option.some.injEq, Prod.mk.injEq] at site
  all_goals
    obtain ⟨rfl, rfl, rfl, rfl⟩ := site
    obtain ⟨status, mode, atStatus, mp, user, translateMode⟩ := flags
    have decoded := fetch_decode mapping m pc _ (by decide) atPC aligned compressed landing grant
    refine retire_of_fetchDecode _ _ _ _ _ _ atPC decoded ?_ ?_
    · have readSource := run_read s _ _ head
      have readReg10 (h : (LeanRV64D.readReg .x10).run s = .ok pointer s) :
          (rX_bits (.Regidx 10)).run s = .ok pointer s := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, h]
      have readReg11 (h : (LeanRV64D.readReg .x11).run s = .ok pointer s) :
          (rX_bits (.Regidx 11)).run s = .ok pointer s := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, h]
      have readReg12 (h : (LeanRV64D.readReg .x12).run s = .ok pointer s) :
          (rX_bits (.Regidx 12)).run s = .ok pointer s := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, h]
      have readReg16 (h : (LeanRV64D.readReg .x16).run s = .ok pointer s) :
          (rX_bits (.Regidx 16)).run s = .ok pointer s := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, h]
      have word sourceReg (source : (rX_bits sourceReg).run s = .ok pointer s) :=
        registerWordRead _ source unmasked status mode atStatus mp user translateMode ram alignWord
      have widthCheck : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
          "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
      change (execute_LOAD _ _ _ false 8).run s = _
      unfold execute_LOAD
      simp only [run_bind]
      erw [widthCheck]
      simp only [show sign_extend (72#12) = (72#64) by rfl,
        show sign_extend (0#12) = (0#64) by rfl, show sign_extend (-16 : BitVec 12) = (-16 : Address) by rfl,
        show sign_extend (-8 : BitVec 12) = (-8 : Address) by rfl]
      first | erw [word _ (readReg10 readSource)]
            | erw [word _ (readReg11 readSource)]
            | erw [word _ (readReg12 readSource)]
            | erw [word _ (readReg16 readSource)]
      change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
      rw [show ∀ data : Address, extend_value false data = data from
        fun data => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
      rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.RangeInsert.RISCV64

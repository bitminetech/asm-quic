import Expected.QuicTPIntRISCV64WriterBridge
import Proofs.QuicTPIntRISCV64Setup
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (add_immediate)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

private theorem bridgeRetire (s after : RAMMachine) (base : Address) (off k : Nat)
    (inside : k < sites.length) (site : sites[k].offset = off)
    (kind : isRVC (halfword off) = true)
    (fetch : BridgeFetch s (linkedAddress base off) off)
    (effect : (executeWriterBridge sites[k].decoded).run (put s .nextPC (linkedAddress base (off+2))) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (linkedAddress base (off+2))) :
    (retireFetched executeWriterBridge).run s = .ok true (put after .PC (linkedAddress base (off+2))) := by
  obtain ⟨mapping,granules⟩ := fetch.granules
  have pcNext : linkedAddress base off + 2 = linkedAddress base (off+2) := by
    unfold linkedAddress
    change base + BitVec.ofNat 64 off + BitVec.ofNat 64 2 = _
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have grant : InitialFetchGranules mapping s (linkedAddress base off) (halfword sites[k].offset)
      (halfword (sites[k].offset+2)) := by rw [site]; exact granules
  have exec : (executeWriterBridge sites[k].decoded).run
      (put s .nextPC (linkedAddress base off + if isRVC (halfword sites[k].offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after := by
    rw [site,if_pos kind,pcNext]
    exact effect
  exact retire_mapped executeWriterBridge mapping s after _ _ sites[k] (List.getElem_mem inside)
    fetch.atPC fetch.aligned fetch.zca fetch.noLanding grant exec next

private theorem move {q t : RAMMachine} (src : regidx) (value : Address)
    (read : (rX_bits src).run q = .ok value q) (written : (wX_bits (.Regidx 11) value).run q = .ok () t) :
    (execute_RTYPE src (.Regidx 0) (.Regidx 11) .ADD).run q = .ok (.Retire_Success ()) t := by
  have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  simp only [execute_RTYPE,run_bind,run_pure,zero,read]
  erw [BitVec.zero_add,written]
  rfl

private theorem widthLoad {q : RAMMachine} (value : Address)
    (read : (vmem_read (.Regidx 2) 136 8 (.Load .Data) false false false).run q = .ok (.Ok value) q) :
    (execute_LOAD 136 (.Regidx 2) (.Regidx 11) false 8).run q =
      .ok (.Retire_Success ()) (put q .x11 value) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
  have imm : sign_extend (m := 64) (136 : BitVec 12) = 136#64 := rfl
  simp only [execute_LOAD,run_bind,width,imm]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false value = value from BitVec.signExtend_eq value]
  rfl

private theorem bridge_run (s : RAMMachine) (base : Address) (stage : Fin 3) (v : WriterSetupData)
    (e : WriterBridgeEntry s base stage v) :
    if stage = 0 then
      (retireFetched executeWriterBridge).run s = .ok true (firstBridge s base v.value) ∧
      (retireFetched executeWriterBridge).run (firstBridge s base v.value) = .ok true (bridgeFinish s base stage v)
    else (retireFetched executeWriterBridge).run s = .ok true (bridgeFinish s base stage v) := by
  rcases stage with ⟨i,hi⟩
  have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases with z|o|t <;> subst i
  · rw [if_pos (show (⟨0,hi⟩ : Fin 3) = 0 by rfl)]
    let q := put s .nextPC (linkedAddress base 50)
    have src : q.regs.get? .x18 = some v.value :=
      (read_put_other _ _ _ _ (by decide : Register.x18 ≠ .nextPC)).trans (e.firstValue rfl)
    have read : (rX_bits (.Regidx 18)).run q = .ok v.value q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x18 v.value src
    have head := bridgeRetire s (put q .x11 v.value) base 48 21 (by decide) rfl (by decide) e.fetch
      (move (.Regidx 18) v.value read rfl)
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))
    let m := firstBridge s base v.value
    let q' := put m .nextPC (linkedAddress base 52)
    have stack : q'.regs.get? .x2 = some v.sp := by
      simpa (disch := decide) only [q',m,firstBridge,read_put_other] using e.sp
    have readSP : (rX_bits (.Regidx 2)).run q' = .ok v.sp q' := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q' .x2 v.sp stack
    have tail := bridgeRetire m (put q' .x10 (v.sp+112)) base 50 22 (by decide) rfl (by decide)
      (e.firstTail rfl) (add_immediate 112 (.Regidx 2) (.Regidx 10) v.sp readSP rfl)
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
    exact ⟨head,tail⟩
  · rw [if_neg (show (⟨1,hi⟩ : Fin 3) ≠ 0 by intro h; have e := congrArg Fin.val h; cases e)]
    let q := put s .nextPC (linkedAddress base 126)
    exact bridgeRetire s (put q .x11 v.value) base 124 54 (by decide) rfl (by decide)
      e.fetch (widthLoad v.value (e.lengthValue rfl))
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))
  · rw [if_neg (show (⟨2,hi⟩ : Fin 3) ≠ 0 by intro h; have e := congrArg Fin.val h; cases e)]
    let q := put s .nextPC (linkedAddress base 200)
    have src : q.regs.get? .x9 = some v.value :=
      (read_put_other _ _ _ _ (by decide : Register.x9 ≠ .nextPC)).trans (e.lastValue rfl)
    have read : (rX_bits (.Regidx 9)).run q = .ok v.value q := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x9 v.value src
    exact bridgeRetire s (put q .x11 v.value) base 198 86 (by decide) rfl (by decide)
      e.fetch (move (.Regidx 9) v.value read rfl)
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))

theorem writer_bridge_equal : WriterBridgeExpected := by
  intro s base stage v e
  dsimp only
  refine ⟨bridge_run s base stage v e,?_⟩
  unfold bridgeFinish
  by_cases zero : stage = 0
  · rw [if_pos zero]
    refine ⟨rfl,read_put _ _ _,?_,?_,?_,?_⟩
    · simpa (disch := decide) only [firstBridge,read_put_other] using e.sp
    · simp (disch := decide) only [firstBridge,read_put,read_put_other]
    · rw [e.firstCursor zero]
      exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans (read_put _ _ _)
    · intro r pc n a b
      simp only [firstBridge,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ n,
        read_put_other _ _ _ _ a,read_put_other _ _ _ _ b]
  · rw [if_neg zero]
    refine ⟨rfl,read_put _ _ _,?_,?_,?_,?_⟩
    · simpa (disch := decide) only [read_put_other] using e.sp
    · exact (read_put_other _ _ _ _ (by decide : Register.x11 ≠ .PC)).trans (read_put _ _ _)
    · simpa (disch := decide) only [read_put_other] using e.nextCursor zero
    · intro r pc n a b
      simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ n,read_put_other _ _ _ _ b]

end Quic.TPInt.RISCV64

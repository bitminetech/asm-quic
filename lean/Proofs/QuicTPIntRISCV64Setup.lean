import Expected.QuicTPIntRISCV64Setup
import Proofs.QuicTPIntRISCV64Fetch
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.TPInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.CloseTimer.RISCV64 (add_immediate)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

theorem retire_mapped (exec : instruction → SailM ExecutionResult) (mapping : LinuxMapping)
    (s after : RAMMachine) (pc next : Address) (site : Site) (inside : site ∈ sites)
    (atPC : s.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (granules : InitialFetchGranules mapping s pc (halfword site.offset) (halfword (site.offset+2)))
    (effect : (exec site.decoded).run (put s .nextPC (pc + if isRVC (halfword site.offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    (retireFetched exec).run s = .ok true (put after .PC next) := by
  have fetched := fetch_from_mapping _ _ _ atPC aligned zca (initialFetchGranules_to_fetchGranules granules)
  have decoded := decode_equal s site inside zca landing
  unfold decode at decoded
  cases c : isRVC (halfword site.offset)
  · simp only [c,Bool.false_eq_true,if_false] at fetched decoded effect
    exact retire_base exec _ _ _ _ atPC fetched decoded effect atNext
  · simp only [c,if_true] at fetched decoded effect
    exact retire_compressed exec _ _ _ _ atPC fetched decoded effect atNext

theorem load_word_into {q t : RAMMachine} (src dst : regidx) (value : Address)
    (read : (vmem_read src 0 8 (.Load .Data) false false false).run q = .ok (.Ok value) q)
    (written : (wX_bits dst value).run q = .ok () t) :
    (execute_LOAD 0 src dst false 8).run q = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run q = .ok () q := rfl
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_LOAD,run_bind,width,imm]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false value = value from BitVec.signExtend_eq value,written]
  rfl

private theorem move_into {q t : RAMMachine} (src dst : regidx) (value : Address)
    (read : (rX_bits src).run q = .ok value q)
    (written : (wX_bits dst value).run q = .ok () t) :
    (execute_RTYPE src (.Regidx 0) dst .ADD).run q = .ok (.Retire_Success ()) t := by
  have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  simp only [execute_RTYPE,run_bind,run_pure,zero,read]
  erw [BitVec.zero_add,written]
  rfl

private theorem executeStep (s : RAMMachine) (base : Address) (v : SetupData)
    (e : SetupEntry s base v) (i : Fin 6) :
    (retireFetched executeSetup).run (setupState s base v i.val) =
      .ok true (setupState s base v (i.val+1)) := by
  rcases i with ⟨n,bound⟩
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hn with h|h|h|h|h|h <;> subst n
  · obtain ⟨even,zca,landing,mapping,grant⟩ := e.fetch 0
    let q := setupState s base v 0
    let staged := setupBefore q base 0
    let after := put staged .x18 v.id
    have effect : (executeSetup sites[14].decoded).run staged =
        .ok (.Retire_Success ()) after := load_word_into (.Regidx 10) (.Regidx 18) v.id e.idLoad rfl
    have advance : setupPC base 0 + (if isRVC (halfword 28) then 2 else 4) = setupPC base 1 := by
      have kind : (if isRVC (halfword 28) then (2 : Address) else 4) = 4 := by decide
      rw [kind]
      change base+28+4 = base+32
      bv_omega
    have exactStep : (executeSetup sites[14].decoded).run
        (put q .nextPC (setupPC base 0 + if isRVC (halfword sites[14].offset) then 2 else 4)) =
        .ok (.Retire_Success ()) after := by
      change (executeSetup sites[14].decoded).run
        (put q .nextPC (setupPC base 0 + if isRVC (halfword 28) then 2 else 4)) = _
      rw [advance]
      exact effect
    exact retire_mapped executeSetup mapping q after (setupPC base 0) (setupPC base 1) sites[14]
      (List.getElem_mem (show 14 < sites.length from by decide)) e.pc even zca landing grant exactStep
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x18)).trans (read_put _ _ _))
  · obtain ⟨even,zca,landing,mapping,grant⟩ := e.fetch 1
    let q := setupState s base v 1
    let staged := setupBefore q base 1
    let after := put staged .x9 v.value
    have effect : (executeSetup sites[15].decoded).run staged =
        .ok (.Retire_Success ()) after := load_word_into (.Regidx 11) (.Regidx 9) v.value e.valueLoad rfl
    have advance : setupPC base 1 + (if isRVC (halfword 32) then 2 else 4) = setupPC base 2 := by
      have kind : (if isRVC (halfword 32) then (2 : Address) else 4) = 2 := by decide
      rw [kind]
      change base+32+2 = base+34
      bv_omega
    have exactStep : (executeSetup sites[15].decoded).run
        (put q .nextPC (setupPC base 1 + if isRVC (halfword sites[15].offset) then 2 else 4)) =
        .ok (.Retire_Success ()) after := by
      change (executeSetup sites[15].decoded).run
        (put q .nextPC (setupPC base 1 + if isRVC (halfword 32) then 2 else 4)) = _
      rw [advance]
      exact effect
    exact retire_mapped executeSetup mapping q after (setupPC base 1) (setupPC base 2) sites[15]
      (List.getElem_mem (show 15 < sites.length from by decide)) (read_put _ _ _) even zca landing grant exactStep
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x9)).trans (read_put _ _ _))
  · obtain ⟨even,zca,landing,mapping,grant⟩ := e.fetch 2
    let q := setupState s base v 2
    let staged := setupBefore q base 2
    let after := put staged .x19 v.capacity
    have effect : (executeSetup sites[16].decoded).run staged =
        .ok (.Retire_Success ()) after := load_word_into (.Regidx 12) (.Regidx 19) v.capacity e.capacityLoad rfl
    have advance : setupPC base 2 + (if isRVC (halfword 34) then 2 else 4) = setupPC base 3 := by
      have kind : (if isRVC (halfword 34) then (2 : Address) else 4) = 4 := by decide
      rw [kind]
      change base+34+4 = base+38
      bv_omega
    have exactStep : (executeSetup sites[16].decoded).run
        (put q .nextPC (setupPC base 2 + if isRVC (halfword sites[16].offset) then 2 else 4)) =
        .ok (.Retire_Success ()) after := by
      change (executeSetup sites[16].decoded).run
        (put q .nextPC (setupPC base 2 + if isRVC (halfword 34) then 2 else 4)) = _
      rw [advance]
      exact effect
    exact retire_mapped executeSetup mapping q after (setupPC base 2) (setupPC base 3) sites[16]
      (List.getElem_mem (show 16 < sites.length from by decide)) (read_put _ _ _) even zca landing grant exactStep
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x19)).trans (read_put _ _ _))
  · obtain ⟨even,zca,landing,mapping,grant⟩ := e.fetch 3
    let q := setupState s base v 3
    let staged := setupBefore q base 3
    let after := put staged .x20 v.output
    have src : staged.regs.get? .x13 = some v.output := by
      simpa (disch := decide) only [staged,q,setupState,setupBefore,setupFinish,read_put_other] using e.output
    have read : (rX_bits (.Regidx 13)).run staged = .ok v.output staged := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read staged .x13 v.output src
    have effect : (executeSetup sites[17].decoded).run staged =
        .ok (.Retire_Success ()) after := move_into (.Regidx 13) (.Regidx 20) v.output read rfl
    have advance : setupPC base 3 + (if isRVC (halfword 38) then 2 else 4) = setupPC base 4 := by
      have kind : (if isRVC (halfword 38) then (2 : Address) else 4) = 2 := by decide
      rw [kind]
      change base+38+2 = base+40
      bv_omega
    have exactStep : (executeSetup sites[17].decoded).run
        (put q .nextPC (setupPC base 3 + if isRVC (halfword sites[17].offset) then 2 else 4)) =
        .ok (.Retire_Success ()) after := by
      change (executeSetup sites[17].decoded).run
        (put q .nextPC (setupPC base 3 + if isRVC (halfword 38) then 2 else 4)) = _
      rw [advance]
      exact effect
    exact retire_mapped executeSetup mapping q after (setupPC base 3) (setupPC base 4) sites[17]
      (List.getElem_mem (show 17 < sites.length from by decide)) (read_put _ _ _) even zca landing grant exactStep
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x20)).trans (read_put _ _ _))
  · obtain ⟨even,zca,landing,mapping,grant⟩ := e.fetch 4
    let q := setupState s base v 4
    let staged := setupBefore q base 4
    let after := put staged .x10 v.valuePointer
    have src : staged.regs.get? .x11 = some v.valuePointer := by
      simpa (disch := decide) only [staged,q,setupState,setupBefore,setupFinish,read_put_other] using e.valuePointer
    have read : (rX_bits (.Regidx 11)).run staged = .ok v.valuePointer staged := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read staged .x11 v.valuePointer src
    have effect : (executeSetup sites[18].decoded).run staged =
        .ok (.Retire_Success ()) after := move_into (.Regidx 11) (.Regidx 10) v.valuePointer read rfl
    have advance : setupPC base 4 + (if isRVC (halfword 40) then 2 else 4) = setupPC base 5 := by
      have kind : (if isRVC (halfword 40) then (2 : Address) else 4) = 2 := by decide
      rw [kind]
      change base+40+2 = base+42
      bv_omega
    have exactStep : (executeSetup sites[18].decoded).run
        (put q .nextPC (setupPC base 4 + if isRVC (halfword sites[18].offset) then 2 else 4)) =
        .ok (.Retire_Success ()) after := by
      change (executeSetup sites[18].decoded).run
        (put q .nextPC (setupPC base 4 + if isRVC (halfword 40) then 2 else 4)) = _
      rw [advance]
      exact effect
    exact retire_mapped executeSetup mapping q after (setupPC base 4) (setupPC base 5) sites[18]
      (List.getElem_mem (show 18 < sites.length from by decide)) (read_put _ _ _) even zca landing grant exactStep
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
  · obtain ⟨even,zca,landing,mapping,grant⟩ := e.fetch 5
    let q := setupState s base v 5
    let staged := setupBefore q base 5
    let after := put staged .x11 (v.frame+136)
    have src : staged.regs.get? .x2 = some v.frame := by
      simpa (disch := decide) only [staged,q,setupState,setupBefore,setupFinish,read_put_other] using e.stack
    have read : (rX_bits (.Regidx 2)).run staged = .ok v.frame staged := by
      simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read staged .x2 v.frame src
    have effect : (executeSetup sites[19].decoded).run staged =
        .ok (.Retire_Success ()) after := add_immediate 136 (.Regidx 2) (.Regidx 11) v.frame read rfl
    have advance : setupPC base 5 + (if isRVC (halfword 42) then 2 else 4) = setupPC base 6 := by
      have kind : (if isRVC (halfword 42) then (2 : Address) else 4) = 2 := by decide
      rw [kind]
      change base+42+2 = base+44
      bv_omega
    have exactStep : (executeSetup sites[19].decoded).run
        (put q .nextPC (setupPC base 5 + if isRVC (halfword sites[19].offset) then 2 else 4)) =
        .ok (.Retire_Success ()) after := by
      change (executeSetup sites[19].decoded).run
        (put q .nextPC (setupPC base 5 + if isRVC (halfword 42) then 2 else 4)) = _
      rw [advance]
      exact effect
    exact retire_mapped executeSetup mapping q after (setupPC base 5) (setupPC base 6) sites[19]
      (List.getElem_mem (show 19 < sites.length from by decide)) (read_put _ _ _) even zca landing grant exactStep
      ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (read_put _ _ _))

theorem setup_equal : SetupExpected := by
  intro s base data entry
  refine ⟨executeStep s base data entry,rfl,read_put _ _ _,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp (disch := decide) only [setupState,setupBefore,setupFinish,read_put,read_put_other,entry.stack]

end Quic.TPInt.RISCV64

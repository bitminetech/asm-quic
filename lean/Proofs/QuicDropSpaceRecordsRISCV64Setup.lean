import Expected.QuicDropSpaceRecordsRISCV64SaveChain
import Proofs.QuicDropSpaceRecordsRISCV64Fetch
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64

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

theorem move_into {q t : RAMMachine} (src dst : regidx) (value : Address)
    (read : (rX_bits src).run q = .ok value q)
    (written : (wX_bits dst value).run q = .ok () t) :
    (execute_RTYPE src (.Regidx 0) dst .ADD).run q = .ok (.Retire_Success ()) t := by
  have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  simp only [execute_RTYPE,run_bind,run_pure,zero,read]
  erw [BitVec.zero_add,written]
  rfl

end Quic.DropSpaceRecords.RISCV64

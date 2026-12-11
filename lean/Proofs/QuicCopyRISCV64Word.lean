import Expected.QuicCopyRISCV64Word
import Proofs.QuicCopyRISCV64Fetch

noncomputable section
namespace Quic.Copy.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

private theorem loadEffect (s : RAMMachine) (src dst : regidx) (word : Address) (t : RAMMachine)
    (read : (vmem_read src 0 8 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (written : (wX_bits dst word).run s = .ok () t) :
    (execute_LOAD 0 src dst false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false word = word from BitVec.signExtend_eq word, written]
  rfl

private theorem storeEffect (s : RAMMachine) (word : Address) (t : RAMMachine)
    (read : (rX_bits (.Regidx 15)).run s = .ok word s)
    (written : (vmem_write (.Regidx 10) 0 8 word (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (.Regidx 15) (.Regidx 10) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, written]
  rfl

private theorem finishStep (s t : RAMMachine) (pc : Address) (inst : instruction)
    (atPC : s.regs.get? .PC = some pc)
    (effect : (scalar inst).run (put s .nextPC (pc + 2#64)) = .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some (pc + 2#64)) :
    (retireDecoded scalar 2 inst).run s = .ok true (put t .PC (pc + 2#64)) := by
  have getPC : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ atPC
  simp only [retireDecoded, run_bind, getPC, run_next_pc, effect, run_tick _ _ next, run_pure]

theorem loadWord : WordLoadExpected := by
  intro mapping s pc offset src dst word loaded choice atPC aligned compressed pads image staged read written next
  have member : offset ∈ sites := by
    rcases choice with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
  have decoded := fetch_decode mapping s pc offset member atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  rcases choice with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals exact finishStep s loaded pc _ atPC (loadEffect staged _ _ word loaded read written) next

theorem storeWord : WordStoreExpected := by
  intro mapping s pc word stored atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 18 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s stored pc _ atPC (storeEffect staged word stored read written) next

end Quic.Copy.RISCV64

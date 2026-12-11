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

private theorem finishStep (s t : RAMMachine) (pc : Address) (width : Nat) (inst : instruction)
    (atPC : s.regs.get? .PC = some pc)
    (effect : (scalar inst).run (put s .nextPC (pc + BitVec.ofNat 64 width)) = .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some (pc + BitVec.ofNat 64 width)) :
    (retireDecoded scalar width inst).run s = .ok true (put t .PC (pc + BitVec.ofNat 64 width)) := by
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
  all_goals exact finishStep s loaded pc 2 _ atPC (loadEffect staged _ _ word loaded read written) next

theorem storeWord : WordStoreExpected := by
  intro mapping s pc word stored atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 18 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s stored pc 2 _ atPC (storeEffect staged word stored read written) next

private theorem byteLoadEffect (s : RAMMachine) (word : BitVec 8) (t : RAMMachine)
    (read : (vmem_read (.Regidx 11) 0 1 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (written : (wX_bits (.Regidx 15) (word.zeroExtend 64)).run s = .ok () t) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 15) true 1).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value true word = word.zeroExtend 64 from rfl, written]
  rfl

private theorem byteStoreEffect (s : RAMMachine) (word : Address) (t : RAMMachine)
    (read : (rX_bits (.Regidx 15)).run s = .ok word s)
    (written : (vmem_write (.Regidx 10) 0 1 (word.truncate 8) (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (.Regidx 15) (.Regidx 10) 1).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) =
      word.truncate 8 := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, written]
  rfl

theorem loadByte : ByteLoadExpected := by
  intro mapping s pc byte loaded atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 30 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s loaded pc 4 _ atPC (byteLoadEffect staged byte loaded read written) next

theorem storeByte : ByteStoreExpected := by
  intro mapping s pc word stored atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 34 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s stored pc 4 _ atPC (byteStoreEffect staged word stored read written) next

theorem resumeLink : ReturnExpected := by
  intro mapping s pc target atPC atLink pcAligned targetAligned misa supervisor machine privilege image
  let staged := put s .nextPC (pc + 2#64)
  have decoded := fetch_decode mapping s pc 48 (by decide) atPC pcAligned
    (zca_enabled s misa)
    (landing_pads_disabled s privilege (user_landing_disabled s misa supervisor machine)) image
  unfold fetchedStep
  rw [run_bind, decoded]
  have link : staged.regs.get? .x1 = some target :=
    (read_put_other s .nextPC .x1 _ (by decide)).trans atLink
  have result := run_link_return staged target (pc + 2#64) link (read_put _ _ _) targetAligned
    (zca_after_nextPC s _ misa) (landing_pads_after_nextPC s _ misa supervisor machine privilege)
  have getPC : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ atPC
  change (retireDecoded scalar 2 (.JALR (0, .Regidx 1, .Regidx 0))).run s = _
  simp only [retireDecoded, run_bind, getPC, run_next_pc, scalar, ← show staged = put s .nextPC (pc + 2#64) from rfl,
    result, run_tick _ _ (read_put _ _ _), run_pure]
  simp [staged, put]
  apply Std.ExtDHashMap.ext_get?
  intro r
  by_cases h : Register.nextPC = r <;> simp [h, Std.ExtDHashMap.get?_insert]

end Quic.Copy.RISCV64

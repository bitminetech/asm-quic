import Expected.QuicDropSpaceRecordsRISCV64Prologue
import Proofs.QuicDropSpaceRecordsRISCV64Fetch
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

private theorem compressedFetch (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (off : Nat)
    (atPC : s.regs.get? .PC = some pc) (aligned : Sail.BitVec.access pc 0 = 0#1)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (granules : InitialFetchGranules mapping s pc (halfword off) (halfword (off+2)))
    (compressed : isRVC (halfword off) = true) : (fetch ()).run s = .ok (.F_RVC (halfword off)) s := by
  have found := fetch_from_mapping _ _ _ atPC aligned feature (initialFetchGranules_to_fetchGranules granules)
  simpa only [compressed,if_true] using found

theorem allocation_equal : AllocationExpected := by
  intro mapping s pc sp atPC atSP align feature landing granules
  let staged := put s .nextPC (pc+2)
  let allocated := put staged .x2 (frameStack sp)
  have source : staged.regs.get? .x2 = some sp :=
    (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans atSP
  have read : (rX_bits (.Regidx 2)).run staged = .ok sp staged := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read staged .x2 sp source
  have effect : (executePrologue (.C_ADDI16SP (-8))).run staged = .ok (.Retire_Success ()) allocated := by
    change (execute_ITYPE (-128) (.Regidx 2) (.Regidx 2) .ADDI).run staged = .ok (.Retire_Success ()) allocated
    refine add_immediate (-128) (.Regidx 2) (.Regidx 2) sp read ?_
    have same : sp + (-128 : Address) = frameStack sp := by unfold frameStack; bv_omega
    change EStateM.Result.ok () (put staged .x2 (sp+(-128 : Address))) = .ok () allocated
    rw [same]
  have site : sites[0] ∈ sites := List.getElem_mem (by decide)
  have decoded := decode_equal s sites[0] site feature landing
  change (decode 0).run s = .ok (.C_ADDI16SP (-8)) s at decoded
  rw [decode,if_pos (show isRVC (halfword 0) = true by decide)] at decoded
  have fetched := compressedFetch mapping s pc 0 atPC align feature granules (by decide)
  exact retire_compressed executePrologue _ _ pc _ atPC fetched decoded effect
    ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x2)).trans (read_put _ _ _))

private theorem saveSite (slot : Fin 13) :
    let i : Fin sites.length := ⟨slot.val+1, by change slot.val+1 < 89; have := slot.isLt; omega⟩
    sites[i.val].offset = saveOffset slot ∧ isRVC (halfword (saveOffset slot)) = true ∧
    sites[i.val].decoded = .C_SDSP (BitVec.ofNat 6 slot.val,.Regidx (saveRegister slot)) := by
  have compressed : ∀ j : Fin 13, isRVC (halfword (saveOffset j)) = true := by decide +kernel
  rcases slot with ⟨n,bound⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst n <;> exact ⟨rfl,compressed _,rfl⟩

private theorem saveAddress (sp : Address) (slot : Fin 13) :
    sp + sign_extend (m := 64) (zero_extend (m := 12) (BitVec.ofNat 6 slot.val +++ 0#3)) =
      saveSlot sp slot := by
  have all : ∀ slot : Fin 13,
      sign_extend (m := 64) (zero_extend (m := 12) (BitVec.ofNat 6 slot.val +++ 0#3)) =
        BitVec.ofNat 64 (8*slot.val) := by decide +kernel
  rw [all]
  rfl

theorem save_equal : SaveExpected := by
  intro mapping s pc sp physical value slot
  dsimp only
  intro atPC align feature landing granules atSP source aligned ram
  let staged := put s .nextPC (pc+2)
  let target := patchWord staged physical value
  let i : Fin sites.length := ⟨slot.val+1, by change slot.val+1 < 89; have := slot.isLt; omega⟩
  obtain ⟨off,compressed,opcode⟩ := saveSite slot
  have decoded := decode_equal s sites[i.val] (List.getElem_mem i.isLt) feature landing
  rw [off,opcode,decode,if_pos compressed] at decoded
  have fetched := compressedFetch mapping s pc (saveOffset slot) atPC align feature granules compressed
  have ptr : (rX_bits (.Regidx 2)).run staged = .ok sp staged := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read staged .x2 sp atSP
  let imm := zero_extend (m := 12) (BitVec.ofNat 6 slot.val +++ 0#3)
  have effect : (executePrologue (.C_SDSP (BitVec.ofNat 6 slot.val,.Regidx (saveRegister slot)))).run staged =
      .ok (.Retire_Success ()) target := by
    change (execute_STORE imm (.Regidx (saveRegister slot)) (.Regidx 2) 8).run staged =
      .ok (.Retire_Success ()) target
    exact run_store_word (.Regidx (saveRegister slot)) imm ram aligned (.Regidx 2) ptr (saveAddress sp slot) source
  exact retire_compressed executePrologue _ _ pc _ atPC fetched decoded effect
    ((congrArg (fun regs => regs.get? .nextPC) (wordRegs staged physical value)).trans (read_put _ _ _))

end Quic.DropSpaceRecords.RISCV64

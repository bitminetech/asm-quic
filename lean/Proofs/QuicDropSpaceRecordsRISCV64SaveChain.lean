import Expected.QuicDropSpaceRecordsRISCV64SaveChain
import Proofs.QuicDropSpaceRecordsRISCV64Prologue
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CloseTimer.RISCV64 (wordRegs)

private theorem pcAdvance (base : Address) (n : Nat) : savePC base n+2 = savePC base (n+1) := by
  unfold savePC
  change (base + BitVec.ofNat 64 (2+2*n)) + BitVec.ofNat 64 2 = _
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  congr 2

private theorem saveState_pc (s : RAMMachine) (base sp : Address) (phys data : Nat → Address) (n : Nat) :
    (saveState s base sp phys data n).regs.get? .PC = some (savePC base n) := by
  cases n with
  | zero => exact read_put _ .PC _
  | succ n =>
    change (put _ .PC (savePC base n+2)).regs.get? .PC = _
    rw [read_put,pcAdvance]

private theorem saveState_sp (s : RAMMachine) (base sp : Address) (phys data : Nat → Address) (n : Nat) :
    (saveState s base sp phys data n).regs.get? .x2 = some (frameStack sp) := by
  induction n with
  | zero =>
    simp only [saveState,afterAllocation,read_put_other _ _ _ _ (by decide : Register.x2 ≠ .PC),read_put]
  | succ n ih =>
    simp only [saveState,afterSave,read_put_other _ _ _ _ (by decide : Register.x2 ≠ .PC),
      read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC),wordRegs,ih]

private theorem join {s a b : RAMMachine} {xs ys : List Address}
    (p : ProloguePath s xs a) (q : ProloguePath a ys b) : ProloguePath s (xs ++ ys) b := by
  induction p with
  | done => exact q
  | next pc step tail ih => exact .next pc step (ih q)

private theorem savedFrame (s : RAMMachine) (base sp : Address) (phys data : Nat → Address)
    (n i : Nat) (out : ∀ slot < n, ∀ j < 8, i ≠ (phys slot+BitVec.ofNat 64 j).toNat) :
    (saveState s base sp phys data n).mem[i]? = s.mem[i]? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (patchWord (put (saveState s base sp phys data n) .nextPC (savePC base n+2)) (phys n) (data n)).mem[i]? = _
    exact (patchWord_outside _ _ _ _ (out n (by omega))).trans
      (ih (fun k hk => out k (by omega)))

theorem save_chain_equal : SaveChainExpected := by
  intro s base sp phys data entry
  dsimp only
  obtain ⟨mapping,granules⟩ := entry.fetchEntry
  have allocate := allocation_equal mapping s base sp entry.atEntry entry.stack entry.entryAligned
    entry.zca entry.noLandingPad granules
  have saved (n : Nat) (bound : n ≤ 13) :
      ProloguePath (saveState s base sp phys data 0) ((List.range n).map (savePC base))
        (saveState s base sp phys data n) := by
    induction n with
    | zero => exact .done _
    | succ n ih =>
      let slot : Fin 13 := ⟨n,by omega⟩
      let q := saveState s base sp phys data n
      let pc := savePC base n
      obtain ⟨aligned,zca,landing,⟨mapping,granules⟩,source,stackAligned,ram⟩ := entry.saveGrant slot
      have atPC : q.regs.get? .PC = some pc := saveState_pc _ _ _ _ _ _
      have atSP : (put q .nextPC (pc+2)).regs.get? .x2 = some (frameStack sp) :=
        (read_put_other _ _ _ _ (by decide : Register.x2 ≠ .nextPC)).trans (saveState_sp _ _ _ _ _ _)
      have step := save_equal mapping q pc (frameStack sp) (phys n) (data n) slot atPC aligned
        zca landing granules atSP source stackAligned ram
      rw [List.range_succ,List.map_append]
      exact join (ih (by omega)) (.next atPC step (.done _))
  refine ⟨.next entry.atEntry allocate (saved 13 (by decide)),?_,saveState_sp _ _ _ _ _ _,?_⟩
  · exact saveState_pc _ _ _ _ _ _
  · intro i outside
    exact savedFrame _ _ _ _ _ _ _ outside

end Quic.DropSpaceRecords.RISCV64

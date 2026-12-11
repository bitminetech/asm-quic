import Expected.QuicTPIntRISCV64Publish
import Proofs.QuicTPIntRISCV64Setup

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

private theorem publish_step (s after : RAMMachine) (base : Address) (n : Fin sites.length) (off width : Nat)
    (atSite : sites[n.val].offset = off)
    (size : (if isRVC (halfword off) then (2 : Address) else 4) = BitVec.ofNat 64 width)
    (entry : PublishFetch s base off)
    (effect : (executePublish sites[n.val].decoded).run (put s .nextPC (linkedAddress base (off+width))) =
      .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (linkedAddress base (off+width))) :
      (retireFetched executePublish).run s = .ok true (put after .PC (linkedAddress base (off+width))) := by
  obtain ⟨mapping,image⟩ := entry.image
  have grant : InitialFetchGranules mapping s (linkedAddress base off)
      (halfword sites[n.val].offset) (halfword (sites[n.val].offset+2)) := by
    rw [atSite]
    exact image
  have advance : linkedAddress base off + BitVec.ofNat 64 width = linkedAddress base (off+width) := by
    simp only [linkedAddress,BitVec.add_assoc,← BitVec.ofNat_add]
  have exec : (executePublish sites[n.val].decoded).run
      (put s .nextPC (linkedAddress base off + if isRVC (halfword sites[n.val].offset) then 2 else 4)) =
      .ok (.Retire_Success ()) after := by
    rw [atSite,size,advance]
    exact effect
  exact retire_mapped executePublish mapping s after _ _ _ (List.getElem_mem n.isLt)
    entry.pc entry.even entry.zca entry.landing grant exec next

theorem publish_equal : PublishExpected := by
  intro s base output physical size e
  dsimp only
  let q := put s .nextPC (linkedAddress base 288)
  let h := publishedHeader s base physical size
  have ptr : (rX_bits (.Regidx 20)).run q = .ok output q := by
    have h := (read_put_other s .nextPC .x20 (linkedAddress base 288) (by decide)).trans e.outputReg
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x20 output h
  have value : (rX_bits (.Regidx 12)).run q = .ok size q := by
    have h := (read_put_other s .nextPC .x12 (linkedAddress base 288) (by decide)).trans e.sizeReg
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read q .x12 size h
  have wrote := run_store_word (.Regidx 12) 0 e.write e.aligned (.Regidx 20) ptr (BitVec.add_zero _) value
  have step1 := publish_step s (patchWord q physical size) base ⟨122,by decide⟩ 284 4 rfl rfl e.hdr wrote
    ((congrArg (·.get? .nextPC) (wordRegs q physical size)).trans (read_put _ _ _))
  let staged := put h .nextPC (linkedAddress base 292)
  have ptr' : (rX_bits (.Regidx 20)).run staged = .ok output staged := by
    have h : staged.regs.get? .x20 = some output := by
      simpa (disch := decide) only [staged,h,publishedHeader,read_put_other,wordRegs] using e.outputReg
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read staged .x20 output h
  have step2 := publish_step h (put staged .x10 (output+8)) base ⟨123,by decide⟩ 288 4 rfl rfl e.arg
    (add_immediate 8 (.Regidx 20) (.Regidx 10) output ptr' rfl)
    ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
  refine ⟨step1,step2,read_put _ _ _,?_,rfl,?_⟩
  · simp (disch := decide) only [publishDestination,read_put_other,read_put]
  · intro r pc next a
    simp only [publishDestination,publishedHeader,wordRegs,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ next,read_put_other _ _ _ _ a]

theorem success_status_equal : SuccessStatusExpected := by
  intro s base e
  dsimp only
  let q := put s .nextPC (linkedAddress base 338)
  have zero : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  have step := publish_step s (put q .x10 0) base ⟨142,by decide⟩ 336 2 rfl rfl e
    (add_immediate 0 (.Regidx 0) (.Regidx 10) 0 zero rfl)
    ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x10)).trans (read_put _ _ _))
  refine ⟨step,read_put _ _ _,?_,rfl,?_⟩
  · simp (disch := decide) only [successStatus,read_put_other,read_put]
  · intro r pc next a
    simp only [successStatus,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,read_put_other _ _ _ _ a]

end Quic.TPInt.RISCV64

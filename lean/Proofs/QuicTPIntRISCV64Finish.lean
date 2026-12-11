import Expected.QuicTPIntRISCV64Finish
import Proofs.QuicTPIntRISCV64Capacity
import Proofs.QuicTPIntRISCV64CopyBytes
import Proofs.QuicTPIntRISCV64Publish
import Proofs.QuicTPIntRISCV64Restore

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

theorem copy_path_of_steps (exec : instruction → SailM ExecutionResult)
    (states : Nat → RAMMachine) (n : Nat)
    (steps : ∀ i : Fin n, (retireFetched exec).run (states i.val) = .ok true (states (i.val+1))) :
    CopyPath exec (states 0) n (states n) := by
  induction n generalizing states with
  | zero => exact .done _
  | succ n ih =>
    exact .step (steps ⟨0,Nat.zero_lt_succ n⟩)
      (ih (fun j => states (j+1)) (fun j => steps ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩))

private theorem gate_matches_capacity (base : Address) (v : FinishData) (limit : v.payload.wire.length ≤ 24) :
    capacityTarget base (finishCapacity v) =
      (if finishShort v then linkedAddress base 338 else linkedAddress base 284) := by
  have size : wireSize (finishCapacity v) = finishSize v := by
    change v.sp+112+finishSize v-(v.sp+112) = finishSize v
    bv_omega
  have sizeNat : (finishSize v).toNat = v.payload.wire.length := by
    unfold finishSize
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  unfold capacityTarget finishShort
  rw [size,sizeNat]
  rfl

theorem finish_equal : FinishExpected := by
  intro s base v e
  dsimp only
  let q := gated s base v
  let p := publication s base v
  let r := finishRestore s base v
  let t := finishDone s base v
  obtain ⟨gateSteps,_,_,_,gateStatus,gateMem,_⟩ := capacity_equal s base (finishCapacity v) e.cap
  have gatePath : CopyPath executeCapacity s 4 q :=
    copy_path_of_steps executeCapacity (capacityState s base (finishCapacity v)) 4 gateSteps
  obtain ⟨loads,stack,link,pc,sp,saved,status,retMem⟩ := restore_equal r base v.sp v.target v.saved e.restore
  have restorePath : CopyPath executeRestore r 15 t := by
    have start := copy_path_of_steps executeRestore (restoreState r base v.saved) 13 loads
    exact start.append (.step stack (.step link (.done _)))
  have publishPath (enough : ¬ finishShort v) :
      CopyPath executePublish q 2 p :=
    let first := publish_equal q base v.output v.header (finishSize v) (e.publish enough)
    .step first.1 (.step first.2.1 (.done _))
  refine ⟨⟨gatePath,?_,restorePath⟩,gate_matches_capacity base v e.bounded,pc,sp,saved,?_⟩
  · intro enough
    obtain ⟨select,word,bytes,_,_,_,_⟩ := copy_equal p base 3 v.payload (e.copy enough)
    have tail := (success_status_equal (finishCopy s base v) base (e.success enough)).1
    refine ⟨publishPath enough,select,word,bytes,?_⟩
    have path := CopyPath.step tail (CopyPath.done _)
    simpa only [r,finishRestore,if_neg enough] using path
  · by_cases short : finishShort v
    · rw [if_pos short]
      exact ⟨status.trans (by simpa only [r,finishRestore,if_pos short,q] using gateStatus),
        retMem.trans (by simpa only [r,finishRestore,if_pos short,q] using gateMem)⟩
    · rw [if_neg short]
      let c := finishCopy s base v
      obtain ⟨_,_,_,_,_,frame,_⟩ := copy_equal p base 3 v.payload (e.copy short)
      have payload := (copy_bytes_equal p base 3 v.payload (e.copy short) e.words).2 e.injective
      obtain ⟨_,_,ok,quiet,_⟩ := success_status_equal c base (e.success short)
      obtain ⟨_,_,_,_,publishedMem,_⟩ := publish_equal q base v.output v.header (finishSize v) (e.publish short)
      have after : t.mem = c.mem :=
        retMem.trans (by simpa only [r,finishRestore,if_neg short,c] using quiet)
      refine ⟨status.trans (by simpa only [r,finishRestore,if_neg short,c] using ok),?_,?_,?_⟩
      · intro i hi
        rw [after]
        exact (frame _ (e.splitOutput i hi)).trans
          ((congrArg (fun m => m[(v.header + BitVec.ofNat 64 i).toNat]?) publishedMem).trans
            (patchWord_byte q v.header (finishSize v) i hi))
      · intro i hi
        rw [after]
        exact payload i hi
      · intro index hdrOut copyOut
        rw [after]
        exact (frame index copyOut).trans
          ((congrArg (fun m => m[index]?) publishedMem).trans
            ((patchWord_outside q v.header (finishSize v) index hdrOut).trans
              (congrArg (fun m => m[index]?) gateMem)))

end Quic.TPInt.RISCV64

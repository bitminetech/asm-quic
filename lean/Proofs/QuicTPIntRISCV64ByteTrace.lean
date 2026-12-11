import Expected.QuicTPIntRISCV64ByteTrace
import Proofs.QuicTPIntRISCV64ByteCopy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Vput.RISCV64 (Observation)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def byteIndex (stage : Fin 4) (i : Fin 7) : Nat :=
  ([47,79,111,135] : List Nat)[stage.val] + Fin.val i

private theorem byteIndexBound (stage : Fin 4) (i : Fin 7) : byteIndex stage i < sites.length := by
  change byteIndex stage i < 158
  exact (show ∀ j : Fin 4, ∀ k : Fin 7, byteIndex j k < 158 from by decide +kernel) stage i

private abbrev byteSite (stage : Fin 4) (i : Fin 7) := sites[byteIndex stage i]'(byteIndexBound stage i)

private def byteDecoded (i : Fin 7) : instruction :=
  ([.C_BEQZ (9,.Cregidx 4), .LOAD (0,.Regidx 11,.Regidx 15,true,1), .STORE (0,.Regidx 15,.Regidx 10,1),
    .C_ADDI (1,.Regidx 10), .C_ADDI (1,.Regidx 11), .C_ADDI (-1,.Regidx 12),
    .C_J (-8)] : List instruction)[i.val]

private theorem byteDecodes (stage : Fin 4) (i : Fin 7) : (byteSite stage i).decoded = byteDecoded i := by
  rcases stage with ⟨n,bound⟩
  rcases i with ⟨i,ib⟩
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have inds : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases ns with h|h|h|h <;> subst n <;> rcases inds with h|h|h|h|h|h|h <;> subst i <;> rfl

private theorem siteOffset (stage : Fin 4) (i : Fin 7) : (byteSite stage i).offset = byteOffset stage i.val :=
  (show ∀ j : Fin 4, ∀ k : Fin 7, (byteSite j k).offset = byteOffset j k.val from by decide +kernel) stage i

private theorem byteAtPC (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteCopyData)
    (e : ByteCopyEntry s base stage v) (i : Fin 7) :
    (byteState s base stage v i.val).regs.get? .PC = some (bytePC base stage i.val) := by
  rcases i with ⟨n,lt⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst n
  · exact e.atHead
  all_goals exact read_put _ _ _


private theorem byteObserve (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteCopyData)
    (e : ByteCopyEntry s base stage v) (i : Fin 7) :
    (Quic.Vput.RISCV64.observe (Quic.Vput.RISCV64.expand (byteDecoded i))).run
      (byteState s base stage v i.val) = .ok (byteEvents base stage v i) (byteState s base stage v i.val) := by
  have pc := byteAtPC s base stage v e i
  have pcread : (get_arch_pc ()).run (byteState s base stage v i.val) =
      .ok (bytePC base stage i.val) (byteState s base stage v i.val) := by
    exact run_read _ .PC _ pc
  have src : (byteState s base stage v 1).regs.get? .x11 = some v.src := by
    simp [byteState,byteBefore,byteFinish,read_put_other,e.srcReg]
  have dst : (byteState s base stage v 2).regs.get? .x10 = some v.dst := by
    simp [byteState,byteBefore,byteFinish,read_put_other,e.dstReg]
  have srcRead : (rX_bits (.Regidx 11)).run (byteState s base stage v 1) =
      .ok v.src (byteState s base stage v 1) := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read _ .x11 _ src
  have dstRead : (rX_bits (.Regidx 10)).run (byteState s base stage v 2) =
      .ok v.dst (byteState s base stage v 2) := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read _ .x10 _ dst
  rcases i with ⟨n,h⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with h0|h0|h0|h0|h0|h0|h0 <;> subst n
  all_goals
    unfold Quic.Vput.RISCV64.observe
    simp only [run_bind,pcread]
  · rfl
  · change (do let a ← rX_bits (.Regidx 11); pure [.fetch (bytePC base stage 1), .read (a+0#64) 1] : SailM (List Observation)).run _ = _
    simp only [run_bind,srcRead,run_pure]
    simp [byteEvents]
  · change (do let a ← rX_bits (.Regidx 10); pure [.fetch (bytePC base stage 2), .write (a+0#64) 1] : SailM (List Observation)).run _ = _
    simp only [run_bind,dstRead,run_pure]
    simp [byteEvents]
  all_goals rfl

theorem byte_trace_equal : ByteTraceExpected := by
  intro s base stage v e i
  let q := byteState s base stage v i.val
  obtain ⟨even,zca,landing,mapping,image⟩ := e.fetch i
  have grant : InitialFetchGranules mapping q (bytePC base stage i.val)
      (halfword (byteSite stage i).offset) (halfword ((byteSite stage i).offset+2)) := by
    rw [siteOffset]
    exact image
  have fetch := fetch_equal mapping q (bytePC base stage i.val) (byteSite stage i)
    (List.getElem_mem (byteIndexBound stage i)) (byteAtPC s base stage v e i) even zca landing grant
  have decoded := byteDecodes stage i
  rw [decoded] at fetch
  have run := (copy_byte_equal s base stage v e).1 i
  change (observeRetire executeByteCopy).run q = _
  unfold observeRetire
  simp only [run_bind,fetch]
  have seen : (Quic.Vput.RISCV64.observe (Quic.Vput.RISCV64.expand (byteDecoded i))).run q =
      .ok (byteEvents base stage v i) q := byteObserve s base stage v e i
  have retired : (retireFetched executeByteCopy).run q =
      .ok true (byteState s base stage v (i.val+1)) := run
  simp only [seen,retired,if_true,run_pure]

end Quic.TPInt.RISCV64

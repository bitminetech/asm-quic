import Expected.QuicTPIntRISCV64WordTrace
import Proofs.QuicTPIntRISCV64WordCopy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Vput.RISCV64 (Observation)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

private def wordIndex (stage : Fin 4) (i : Fin 7) : Nat :=
  ([40,72,104,128] : List Nat)[stage.val] + Fin.val i

private theorem wordIndexBound (stage : Fin 4) (i : Fin 7) : wordIndex stage i < sites.length := by
  change wordIndex stage i < 158
  exact (show ∀ j : Fin 4, ∀ k : Fin 7, wordIndex j k < 158 from by decide +kernel) stage i

private abbrev wordSite (stage : Fin 4) (i : Fin 7) := sites[wordIndex stage i]'(wordIndexBound stage i)

private def wordDecoded (i : Fin 7) : instruction :=
  ([.BTYPE (16,.Regidx 14,.Regidx 12,.BLTU), .C_LD (0,.Cregidx 3,.Cregidx 7),
    .C_SD (0,.Cregidx 2,.Cregidx 7), .C_ADDI (8,.Regidx 10), .C_ADDI (8,.Regidx 11),
    .C_ADDI (-8,.Regidx 12), .C_J (-7)] : List instruction)[i.val]

private theorem wordDecodes (stage : Fin 4) (i : Fin 7) : (wordSite stage i).decoded = wordDecoded i := by
  rcases stage with ⟨n,bound⟩
  rcases i with ⟨i,ib⟩
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  have inds : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases ns with h|h|h|h <;> subst n <;> rcases inds with h|h|h|h|h|h|h <;> subst i <;> rfl

private theorem siteOffset (stage : Fin 4) (i : Fin 7) : (wordSite stage i).offset = wordOffset stage i.val :=
  (show ∀ j : Fin 4, ∀ k : Fin 7, (wordSite j k).offset = wordOffset j k.val from by decide +kernel) stage i

private theorem wordAtPC (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordCopyData)
    (e : WordCopyEntry s base stage v) (i : Fin 7) :
    (wordState s base stage v i.val).regs.get? .PC = some (wordPC base stage i.val) := by
  rcases i with ⟨n,lt⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with h|h|h|h|h|h|h <;> subst n
  · exact e.atHead
  all_goals exact read_put _ _ _

private theorem wordObserve (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordCopyData)
    (e : WordCopyEntry s base stage v) (i : Fin 7) :
    (Quic.Vput.RISCV64.observe (Quic.Vput.RISCV64.expand (wordDecoded i))).run
      (wordState s base stage v i.val) = .ok (wordEvents base stage v i) (wordState s base stage v i.val) := by
  have pc := wordAtPC s base stage v e i
  have pcread : (get_arch_pc ()).run (wordState s base stage v i.val) =
      .ok (wordPC base stage i.val) (wordState s base stage v i.val) := by
    exact run_read _ .PC _ pc
  have src : (wordState s base stage v 1).regs.get? .x11 = some v.src := by
    simp [wordState,wordBefore,wordFinish,read_put_other,e.srcReg]
  have dst : (wordState s base stage v 2).regs.get? .x10 = some v.dst := by
    simp [wordState,wordBefore,wordFinish,read_put_other,e.dstReg]
  have srcRead : (rX_bits (.Regidx 11)).run (wordState s base stage v 1) =
      .ok v.src (wordState s base stage v 1) := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read _ .x11 _ src
  have dstRead : (rX_bits (.Regidx 10)).run (wordState s base stage v 2) =
      .ok v.dst (wordState s base stage v 2) := by
    simpa [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg] using run_read _ .x10 _ dst
  rcases i with ⟨n,h⟩
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with h0|h0|h0|h0|h0|h0|h0 <;> subst n
  all_goals
    unfold Quic.Vput.RISCV64.observe
    simp only [run_bind,pcread]
  · rfl
  · change (do let a ← rX_bits (.Regidx 11); pure [.fetch (wordPC base stage 1), .read (a+0#64) 8] : SailM (List Observation)).run _ = _
    simp only [run_bind,srcRead,run_pure]
    simp [wordEvents]
  · change (do let a ← rX_bits (.Regidx 10); pure [.fetch (wordPC base stage 2), .write (a+0#64) 8] : SailM (List Observation)).run _ = _
    simp only [run_bind,dstRead,run_pure]
    simp [wordEvents]
  all_goals rfl

theorem word_trace_equal : WordTraceExpected := by
  intro s base stage v e i
  let q := wordState s base stage v i.val
  obtain ⟨even,zca,landing,mapping,image⟩ := e.fetch i
  have grant : InitialFetchGranules mapping q (wordPC base stage i.val)
      (halfword (wordSite stage i).offset) (halfword ((wordSite stage i).offset+2)) := by
    rw [siteOffset]
    exact image
  have fetch := fetch_equal mapping q (wordPC base stage i.val) (wordSite stage i)
    (List.getElem_mem (wordIndexBound stage i)) (wordAtPC s base stage v e i) even zca landing grant
  have decoded := wordDecodes stage i
  rw [decoded] at fetch
  have run := (copy_word_equal s base stage v e).1 i
  change (observeRetire executeWordCopy).run q = _
  unfold observeRetire
  simp only [run_bind,fetch]
  have seen : (Quic.Vput.RISCV64.observe (Quic.Vput.RISCV64.expand (wordDecoded i))).run q =
      .ok (wordEvents base stage v i) q := wordObserve s base stage v e i
  have retired : (retireFetched executeWordCopy).run q =
      .ok true (wordState s base stage v (i.val+1)) := run
  simp only [seen,retired,if_true,run_pure]

end Quic.TPInt.RISCV64

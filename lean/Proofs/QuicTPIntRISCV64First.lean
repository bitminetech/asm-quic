import Proofs.QuicTPIntRISCV64FinishPath

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {base : Address} {p : CallPlan} {s : RAMMachine}

private theorem savePath (away : Away base p.target) (run : ProloguePath s pcs t)
    (within : ∀ pc ∈ pcs, ∃ i < 28, pc = linkedAddress base i) : Until base p s t := by
  induction run with
  | done => exact .done _
  | @next u v w pc tail atPC step _ ih =>
    obtain ⟨i,hi,rfl⟩ := within pc List.mem_cons_self
    have tag : i < 368 ∧ blockAt i = .prologue := ⟨by omega,by simp [blockAt,hi]⟩
    exact (sitePath away tag atPC step).trans (ih (fun a h => within a (List.mem_cons_of_mem _ h)))

private theorem beginPath (away : Away base p.target) (g : CallGrant s base p)
    (run : CallExecution s base p) : Until base p s (widthReturn p.width) := by
  obtain ⟨saves,_,jump,_⟩ := run
  have saved := savePath away saves (by
    intro pc mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨0,by decide,by simp [linkedAddress]⟩
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨2+2 * i,by have := List.mem_range.mp h;omega,rfl⟩)
  let q := callSaved s base p
  obtain ⟨steps,_,pc,_⟩ := setup_equal q base p.input g.setup
  let off := fun i : Fin 6 => ([28,32,34,38,40,42] : List Nat)[i.val]
  have tags : ∀ i : Fin 6, off i < 368 ∧ blockAt (off i) = .setup := by unfold off;decide +kernel
  have start := pathOfSteps (setupState q base p.input) 6 (base := base) (p := p) (by
    intro i
    refine sitePath away (tags i) ?_ (steps i)
    have ks := (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl
    · exact g.setup.pc
    all_goals exact read_put _ _ _)
  have jal := sitePath (off := 44) (b := .prologue) away (by decide) pc jump
  exact saved.trans (start.trans (jal.trans (widthPath away g)))

private theorem bridgePath (away : Away base p.target) {k v} (e : WriterBridgeEntry s base k v) :
    Until base p s (bridgeFinish s base k v) := by
  have tag : ∀ k : Fin 3, bridgeOffset k < 368 ∧ blockAt (bridgeOffset k) = .bridge := by decide +kernel
  have run := (writer_bridge_equal _ _ _ _ e).1
  split at run
  · rename_i first
    exact (sitePath away (tag k) e.fetch.atPC run.1).trans
      (sitePath (off := 50) (b := .bridge) away (by decide) (e.firstTail first).atPC run.2)
  · exact sitePath away (tag k) e.fetch.atPC run

private theorem stagePath (away : Away base p.target) (g : CallGrant s base p)
    (run : CallExecution s base p) (k : Fin 3) :
    Until base p (stageStart base p k) (stageDone base k (p.stage k)) := by
  obtain ⟨_,_,_,_,_,_,stages,_⟩ := run
  obtain ⟨_,_,jump,⟨tr,leaf⟩,_⟩ := stages k
  obtain ⟨_,e⟩ := (admitCall g).stages k
  let v := (p.stage k).data
  let m := (p.stage k).material
  let q := bridgeFinish (stageStart base p k) base k v
  obtain ⟨steps,pc,_⟩ := writer_setup_equal q base k v e.setup
  have tags : ∀ k : Fin 3, ∀ i : Fin 7, writerOffset k+2 * i.val < 368 ∧
      blockAt (writerOffset k+2 * i.val) = .writer := by decide +kernel
  have start := pathOfSteps (writerState q base k v) 7 (base := base) (p := p) (by
    intro i
    refine sitePath away (tags k i) ?_ (steps i)
    have ks := (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact e.setup.atStart
    all_goals exact read_put _ _ _)
  have js : ∀ k : Fin 3, callOffset (writerCallIndex k) < 368 ∧
      blockAt (callOffset (writerCallIndex k)) = .prologue := by decide +kernel
  have jal := sitePath away (js k) pc jump
  let t := writerReturn (p.stage k).leaf
  have r := e.returned t tr leaf
  have step := (writer_result_equal _ _ _ _ r).1
  have rs : ∀ k : Fin 3, ∀ i : Fin 4, writerResultOffset k i.val < 368 ∧
      blockAt (writerResultOffset k i.val) = .result := by decide +kernel
  have after := pathOfSteps (writerResultState t base k (stageResultData v m)) 4
    (fun i => sitePath away (rs k i) (r.fetch i).pc (step i))
  have copy := copyPath away (e.copy t tr leaf)
  exact (bridgePath away e.bridge).trans (start.trans (jal.trans ((writerPath away g k).trans
    (after.trans copy))))

theorem firstReturn (away : Away base p.target) (g : CallGrant s base p)
    (run : CallExecution s base p) :
    Returned base p s (finishDone (stageDone base 2 (p.stage 2)) base p.finish) := by
  obtain ⟨_,_,pc,_⟩ := finish_equal _ _ _ g.finish
  rw [g.finishTarget] at pc
  have pre := beginPath away g run
  have body := (stagePath away g run 0).trans ((stagePath away g run 1).trans (stagePath away g run 2))
  exact ⟨pre.trans (body.trans (finishPath away g.finish)),pc⟩

end Quic.TPInt.RISCV64

import Proofs.QuicTPIntRISCV64CopyPath

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {base : Address} {p : CallPlan} {s : RAMMachine}

private theorem restorePath (away : Away base p.target) {sp target saved}
    (g : RestoreEntry s base sp target saved) :
    Until base p s (returnedState (restoredStack (restoreState s base saved 13) base sp) base target) := by
  obtain ⟨loads,stack,link,_⟩ := restore_equal _ _ _ _ _ g
  have tags : ∀ i : Fin 15, restoreOffset i.val < 368 ∧ blockAt (restoreOffset i.val) = .restore :=
    by decide +kernel
  have path := pathOfSteps (restoreState s base saved) 13
    (fun i => sitePath away (tags ⟨i.val,by omega⟩) (g.fetch i).atPC (loads i))
  have tail := sitePath away (tags 13) g.deallocate.atPC stack
  exact path.trans (tail.trans (sitePath away (tags 14) g.returnFetch.atPC link))

theorem finishPath (away : Away base p.target) {v : FinishData} (g : FinishEntry s base v) :
    Until base p s (finishDone s base v) := by
  have tags : ∀ i : Fin 4, capacityOffset i.val < 368 ∧ blockAt (capacityOffset i.val) = .capacity :=
    by decide +kernel
  have steps := (capacity_equal _ _ _ g.cap).1
  have gate : Until base p s (gated s base v) := by
    refine pathOfSteps (capacityState s base (finishCapacity v)) 4 (fun i => sitePath away (tags i) ?_ (steps i))
    have ks := (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 from by decide) i
    rcases ks with rfl | rfl | rfl | rfl
    · exact g.cap.pc
    all_goals exact read_put _ _ _
  have tail := restorePath away g.restore
  refine gate.trans (Prefix.trans ?_ tail)
  unfold finishRestore
  split
  · exact .done _
  · rename_i enough
    have pub := g.publish enough
    obtain ⟨head,arg,_⟩ := publish_equal _ _ _ _ _ pub
    have done := (success_status_equal _ _ (g.success enough)).1
    have a := sitePath (off := 284) (b := .publish) away (by decide) pub.hdr.pc head
    have b := sitePath (off := 288) (b := .publish) away (by decide) pub.arg.pc arg
    have c := copyPath away (g.copy enough)
    have d := sitePath (off := 336) (b := .publish) away (by decide) (g.success enough).pc done
    exact a.trans (b.trans (c.trans d))

end Quic.TPInt.RISCV64

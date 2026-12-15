import Expected.QuicConnDeadlineBaseline
import Proofs.QuicConnDeadlineLinked

namespace Quic.ConnDeadline
open Quic.Baseline (Equal)
open Quic.Put24.Contract (Profile)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (First)
open Quic.WakeAt.Registered (Machine)

variable {p : Profile}

theorem invoke (m : Machine p) (checked : Equal m.Requirements)
    {d : Data p} {j : Fin 8} {time prior : Word} {s : m.State}
    (entry : m.admitted (d.ch j) s)
    (key : m.publicKey (d.ch j) s = d.key p j time prior) :
    ∃ t, Invocation m d j time prior s t := by
  have execution : m.Execution := checked.terminationAndBounds
  obtain ⟨t,run⟩ := execution.1 _ _ entry
  have out : m.Output s t := checked.referenceOutput _ _ _ _ entry run
  have abi : m.returned (d.ch j) s t := checked.callingConvention.2 _ _ _ _ entry run
  have zero : m.status t = some 0 := checked.referenceStatus _ _ _ _ entry run
  rw [key] at run
  exact ⟨t,entry,key,run,out,abi,zero⟩

variable (m : Model p)

theorem baseline (checked : Equal m.child.Requirements) (total : Total m) :
    Equal (requirements m) := by
  have allRuns : Every m := by
    intro c t run
    obtain ⟨u,es,w⟩ := total c
    exact ⟨es,First.unique w.first run ▸ w⟩
  have results : Results m := by
    intro c t run
    obtain ⟨_,w⟩ := allRuns c t run
    exact ⟨w.result,w.frame⟩
  have rollback : Rollback m := fun c t run bad => bad (results c t run).1.1
  have independent : Independent m := by
    intro c d prior same t u x y
    have a := (results c t x).1
    have b := (results d u y).1
    refine ⟨a.1.trans b.1.symm,?_⟩
    rw [a.2,b.2,Data.result,Data.result,reference,reference,prior,same]
  have obs {α : Type} (f : List Obs → α) : Observation m f := by
    intro c d h t u x y
    obtain ⟨es,a⟩ := allRuns c t x
    obtain ⟨fs,b⟩ := allRuns d u y
    refine ⟨es,fs,a,b,?_⟩
    rw [a.trace,b.trace,h.1,h.2]
  exact ⟨results,results,results,independent,rollback,⟨results,allRuns⟩,
    allRuns,⟨results,allRuns⟩,allRuns,allRuns,allRuns,⟨results,allRuns⟩,⟨results,allRuns⟩,
    ⟨Linked.registered p,checked,allRuns⟩,allRuns,allRuns,allRuns,⟨total,allRuns⟩,total,
    obs id,obs id,obs id,fun _ => obs _,⟨results,obs id⟩,fun _ => obs _,allRuns,allRuns,allRuns,allRuns⟩

end Quic.ConnDeadline

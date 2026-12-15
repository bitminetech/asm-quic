import Expected.QuicLookupBaseline
import Proofs.QuicLookupGeometry

namespace Quic.Lookup
open Quic.Baseline (Equal)
open Quic.Put24.Contract (Profile Load)
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Inputs Pointers Obs Machine Agrees Entered)
open Quic.SetLossTimer.RFC9002 (First)
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

theorem reverse {a b : Inputs} (h : Agrees a b) : Agrees b a :=
  ⟨h.table.symm,h.count.symm,h.stride.symm,h.handle.symm,
   fun v => (h.gen (h.valid.mpr v)).symm,
   fun v c => (h.flag (h.valid.mpr v) ((h.current (h.valid.mpr v)).mpr c)).symm⟩

theorem chain {a b c : Inputs} (h : Agrees a b) (j : Agrees b c) : Agrees a c :=
  ⟨h.table.trans j.table,h.count.trans j.count,h.stride.trans j.stride,h.handle.trans j.handle,
   fun v => (h.gen v).trans (j.gen (h.valid.mp v)),
   fun v u => (h.flag v u).trans (j.flag (h.valid.mp v) ((h.current v).mp u))⟩

variable {p : Profile} {k : TableKind} (m : Model p k)

theorem nestedTrace (child : Machine p) (checked : Equal (Slot.Registered.requirements child))
    {c d : Data p k} (h : Public c d) {es fs : List Obs}
    (x : Nested child c es) (y : Nested child d fs) : es = fs := by
  obtain ⟨a,t,ea,pa,va,ra⟩ := x
  obtain ⟨b,u,eb,pb,vb,rb⟩ := y
  rw [← h.1,← h.2.1] at eb
  rw [← h.2.1] at rb
  rw [← h.1] at pb
  have tr : Slot.Registered.Traces child := checked.publicControlAndAddresses
  exact tr _ _ _ a es t b fs u ea eb (pa.trans pb.symm)
    (chain (reverse va) (chain h.2.2 vb)) ra rb

theorem baseline (checked : Equal (Slot.Registered.requirements m.child)) (total : Total m) :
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
    intro c d h t u x y
    have a := (results c t x).1
    have b := (results d u y).1
    refine ⟨a.1.trans b.1.symm,fun i hi => ?_⟩
    rw [a.2 i hi,b.2 i hi,h.2.2.answer]
  have obs {α : Type} (f : List Obs → α) : Observation m f := by
    intro c d h t u x y
    obtain ⟨es,a⟩ := allRuns c t x
    obtain ⟨fs,b⟩ := allRuns d u y
    obtain ⟨xs,rx,ex⟩ := a.trace
    obtain ⟨ys,ry,ey⟩ := b.trace
    refine ⟨es,fs,a,b,?_⟩
    rw [ex,ey,h.1,nestedTrace m.child checked h rx ry]
  exact ⟨results,results,⟨results,Slot.candidate_address⟩,independent,rollback,⟨results,allRuns⟩,
    allRuns,⟨results,allRuns⟩,allRuns,allRuns,allRuns,⟨results,allRuns⟩,⟨results,allRuns⟩,
    ⟨Linked.registered p k,checked,allRuns⟩,allRuns,allRuns,allRuns,⟨total,allRuns⟩,total,
    obs id,obs id,obs id,fun _ => obs _,⟨results,obs id⟩,fun _ => obs _,allRuns,allRuns,allRuns,allRuns⟩

end Quic.Lookup

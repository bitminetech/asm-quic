import Expected.QuicStreamCloseBaseline
import Proofs.QuicStreamCloseGeometry

namespace Quic.StreamClose
open Quic.Baseline (Equal)
open Quic.Put24.Contract (Profile)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {p : Profile} (m : Model p)

theorem nestedTrace (checked : Equal (Lookup.requirements m.child))
    {c d : Data p} (h : Public c d) {es fs : List Obs}
    (x : Nested m.child c es) (y : Nested m.child d fs) : es = fs := by
  obtain ⟨a,t,pa,_,wa⟩ := x
  obtain ⟨b,u,pb,_,wb⟩ := y
  obtain ⟨xs,rx,ex⟩ := wa.trace
  obtain ⟨ys,ry,ey⟩ := wb.trace
  have same : Lookup.Public (m.child.data a) (m.child.data b) :=
    ⟨pa.1.symm.trans (h.2.1.trans pb.1),
     pa.2.1.symm.trans (h.2.2.1.trans pb.2.1),
     Lookup.chain (Lookup.reverse pa.2.2) (Lookup.chain h.2.2.2 pb.2.2)⟩
  have leaf : Equal (Slot.Registered.requirements m.child.child) := checked.calleePreconditions.2.1
  rw [ex,ey,same.1,Lookup.nestedTrace _ leaf same rx ry]

theorem safeField : SafeField m := by
  intro c d yes
  obtain ⟨fit,align⟩ := flagsFit d yes
  exact ⟨fit.1,align,fun _ hit => fit.sub hit,marked _⟩

theorem baseline (checked : Equal (Lookup.requirements m.child)) (total : Total m) :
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
    intro c d h same t u x y
    have a := (results c t x).1
    have b := (results d u y).1
    refine ⟨a.1.trans b.1.symm,fun off v hit i hi => ?_⟩
    have ref : Reference (m.data c) = Reference (m.data d) := by
      rw [resolution,resolution,h.2.2.2.answer,same]
    exact (a.2 off v hit i hi).trans (b.2 off v (ref ▸ hit) i hi).symm
  have obs {α : Type} (f : List Obs → α) : Observation m f := by
    intro c d h t u x y
    obtain ⟨es,a⟩ := allRuns c t x
    obtain ⟨fs,b⟩ := allRuns d u y
    obtain ⟨xs,rx,ex⟩ := a.trace
    obtain ⟨ys,ry,ey⟩ := b.trace
    refine ⟨es,fs,a,b,?_⟩
    rw [ex,ey,nestedTrace m checked h rx ry]
    simp only [recorded,Data.base,h.1,h.2.1,h.2.2.2.answer]
  exact ⟨results,results,⟨results,safeField m⟩,independent,rollback,⟨results,allRuns⟩,
    allRuns,⟨results,allRuns⟩,allRuns,allRuns,allRuns,⟨results,allRuns⟩,⟨results,allRuns⟩,
    ⟨Linked.registered p,checked,allRuns⟩,allRuns,allRuns,allRuns,⟨total,allRuns⟩,total,
    obs id,obs id,obs id,fun _ => obs _,⟨results,obs id⟩,fun _ => obs _,allRuns,allRuns,allRuns,allRuns⟩

end Quic.StreamClose

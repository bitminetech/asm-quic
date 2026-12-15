import Expected.QuicOnStreamResetBaseline
import Proofs.QuicOnStreamResetGeometry

namespace Quic.OnStreamReset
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

theorem baseline (checked : Equal (Lookup.requirements m.child))
    (sameProfile : m.resetProfile = p)
    (reset : Equal (StreamResetLocal.Registered.requirements m.reset))
    (unique : Unique m) (apart : Separate m) (total : Total m) :
    Equal (requirements m) := by
  have allRuns : Every m := by
    intro c t run
    obtain ⟨u,es,w⟩ := total c
    suffices eq : u = t from ⟨es,eq ▸ w⟩
    obtain ⟨a,pa,ha⟩ := w.first
    obtain ⟨b,pb,hb⟩ := run
    have ab := First.unique pa pb
    subst b
    rcases ha with ⟨stop,eq⟩ | ⟨start,xs,i,rx,sx,_⟩ <;>
      rcases hb with ⟨fin,e⟩ | ⟨beginning,ys,j,ry,sy,_⟩
    · exact eq.symm.trans e
    · exact False.elim (apart c a stop beginning)
    · exact False.elim (apart c a fin start)
    · have ij := unique c a xs i ys j rx ry
      subst j
      exact First.unique sx sy
  have results : Results m := by
    intro c t run
    obtain ⟨_,w⟩ := allRuns c t run
    exact ⟨w.result,w.frame⟩
  have rollback : Rollback m := fun c t run bad => bad (results c t run).1.1
  have obs {α : Type} (f : Trace → α) : Observation m f := by
    rintro c d ⟨h,k⟩ t u x y
    obtain ⟨es,a⟩ := allRuns c t x
    obtain ⟨fs,b⟩ := allRuns d u y
    obtain ⟨xs,cs,rx,cx,ex⟩ := a.trace
    obtain ⟨ys,ds,ry,dy,ey⟩ := b.trace
    refine ⟨es,fs,a,b,?_⟩
    have cleanup : cs = ds := by
      rcases cx with ⟨z,nil⟩|⟨live,i,r,l,ready,ran,ka⟩ <;>
        rcases dy with ⟨z',nil'⟩|⟨live',j,s,l',ready',ran',kb⟩
      · exact nil.trans nil'.symm
      · exact False.elim (live' (h.2.2.2.answer.symm.trans z))
      · exact False.elim (live (h.2.2.2.answer.trans z'))
      · exact reset.publicControlAndAddresses l i cs r l' j ds s ready ran ready' ran'
          (ka.trans ((k live live').trans kb.symm))
    rw [ex,ey,nestedTrace m checked h rx ry,cleanup]
    simp only [recorded,Data.base,h.1,h.2.1,h.2.2.2.answer]
  exact ⟨results,results,results,⟨results,allRuns⟩,rollback,⟨results,allRuns⟩,
    allRuns,⟨results,allRuns⟩,allRuns,allRuns,allRuns,⟨results,allRuns⟩,⟨results,allRuns⟩,
    ⟨Linked.registered p,checked,sameProfile,reset,allRuns⟩,allRuns,allRuns,allRuns,⟨total,allRuns⟩,total,
    obs id,obs id,obs id,fun _ => obs _,⟨results,obs id⟩,fun _ => obs _,allRuns,allRuns,allRuns,allRuns⟩

end Quic.OnStreamReset

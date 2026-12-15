import Expected.QuicOnCloseBaseline
import Proofs.QuicOnCloseLinked
import Proofs.QuicLookupChild

namespace Quic.OnClose
open Quic.Baseline (Equal)
open Quic.ConnClose.Registered (Event embed Run steps)
open Quic.Put24.Contract (Profile)
open Quic.Slot.Registered (Obs)
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {p : Profile} (m : Model p)

theorem nestedTrace (checked : Equal (Lookup.requirements m.child))
    {c d : Data p} (h : Lookup.Public c.d d.d) {es fs : List Obs}
    (x : Nested m.child c es) (y : Nested m.child d fs) : es = fs := by
  obtain ⟨a,t,pa,_,wa⟩ := x
  obtain ⟨b,u,pb,_,wb⟩ := y
  obtain ⟨xs,rx,ex⟩ := wa.trace
  obtain ⟨ys,ry,ey⟩ := wb.trace
  have same : Lookup.Public (m.child.data a) (m.child.data b) :=
    ⟨pa.1.symm.trans (h.1.trans pb.1),
     pa.2.1.symm.trans (h.2.1.trans pb.2.1),
     Lookup.chain (Lookup.reverse pa.2.2) (Lookup.chain h.2.2 pb.2.2)⟩
  have leaf : Equal (Slot.Registered.requirements m.child.child) := checked.calleePreconditions.2.1
  rw [ex,ey,same.1,Lookup.nestedTrace _ leaf same rx ry]


structure TracePlan where
  setup : List Obs
  skip : List Obs
  forward : List Obs
  exit : List Obs

def TracePlan.head (a : TracePlan) (xs : List Obs) := (a.setup ++ xs) ++ a.forward
def TracePlan.direct (a : TracePlan) (xs : List Obs) := (a.setup ++ xs) ++ (a.skip ++ a.exit)
def TracePlan.trace (a : TracePlan) (xs : List Obs) (ys : List Event) :=
  ((a.head xs).map embed ++ ys) ++ a.exit.map embed

def Final (c : m.Call) (t : m.State) :=
  m.stop c t ∧ m.abi c t ∧ m.frame c t ∧ Gives m c t

inductive Dispatch (c : m.Call) (a : TracePlan) : Prop where
  | bypass {xs t} (no : ¬ (m.data c).active) (lookup : Nested m.child (m.data c) xs)
      (path : m.route c (m.initial c) (a.direct xs) t)
      (first : Boundary m c (m.initial c) t) (out : Final m c t)
      (small : (a.direct xs).length ≤ limit p) : Dispatch c a
  | forward {xs s} (yes : (m.data c).active) (lookup : Nested m.child (m.data c) xs)
      (path : m.route c (m.initial c) (a.head xs) s)
      (first : Boundary m c (m.initial c) s) (pc : m.atClose c s)
      (entry : m.close.entry (m.data c).close (m.enter c s))
      (view : m.close.publicView (m.enter c s) = (m.data c).publicClose)
      (small : (a.head xs).length + a.exit.length ≤ 32 + Lookup.limit p .connection)
      (resume : ∀ z ys, Run m.close (m.data c).close (m.enter c s) z ys →
        ∃ t, m.route c (m.leave z) a.exit t ∧ Boundary m c (m.leave z) t ∧ Final m c t) :
      Dispatch c a

def Recorded (c : m.Call) (a : TracePlan) (es : List Event) :=
  ∃ xs, Nested m.child (m.data c) xs ∧
    ((¬ (m.data c).active ∧ es = (a.direct xs).map embed) ∨
      ((m.data c).active ∧ ∃ s ys, m.close.publicView s = (m.data c).publicClose ∧
        m.close.schedule s ys ∧ es = a.trace xs ys))

def Checked := Equal (ConnClose.Registered.requirements (Linked.profile p) m.close)

theorem fulfill (checked : Checked m) (c : m.Call) (a : TracePlan)
    (different : ∀ s, m.stop c s → m.atClose c s → False)
    (h : Dispatch m c a) :
    (∃ t es, Witness m c t es) ∧
    ∀ t, Returned m c t → ∃ es, Witness m c t es ∧ Recorded m c a es := by
  cases h with
  | @bypass xs t no lookup path first out small =>
    have w : Witness m c t ((a.direct xs).map embed) :=
      ⟨⟨t,first,.inl ⟨out.1,rfl⟩⟩,.direct no lookup path,by rw [List.length_map];exact small,out.2.1,out.2.2.1,out.2.2.2⟩
    refine ⟨⟨_,_,w⟩,?_⟩
    rintro u ⟨s,hp,rest⟩
    have eq := First.unique first hp
    subst s
    rcases rest with ⟨_,rfl⟩ | ⟨pc,_⟩
    · exact ⟨_,w,xs,lookup,.inl ⟨no,rfl⟩⟩
    · exact (different _ out.1 pc).elim
  | @forward xs s yes lookup path first pc entry view small resume =>
    obtain ⟨ys,z,ran,len⟩ := checked.terminationAndBounds _ _ entry
    have make (v : m.close.State) (zs : List Event)
        (run : Run m.close (m.data c).close (m.enter c s) v zs)
        (size : zs.length ≤ steps (Linked.profile p)) :
        ∃ t, Boundary m c (m.leave v) t ∧ Witness m c t (a.trace xs zs) := by
      obtain ⟨t,last,hp,out⟩ := resume v zs run
      refine ⟨t,hp,⟨s,first,.inr ⟨pc,v,zs,run.2.1,hp,out.1⟩⟩,
        .called yes lookup path pc entry view run last,?_,out.2.1,out.2.2.1,out.2.2.2⟩
      simp only [TracePlan.trace,List.length_append,List.length_map,limit]
      omega
    obtain ⟨t,_,w⟩ := make z ys ran len
    refine ⟨⟨_,_,w⟩,?_⟩
    rintro u ⟨q,hp,rest⟩
    have eq := First.unique first hp
    subst q
    rcases rest with ⟨stop,_⟩ | ⟨_,v,zs,fetch,last,_⟩
    · exact (different _ stop pc).elim
    have replay : ConnClose.Registered.Replay m.close := checked.referenceOutput.1
    obtain ⟨same,run⟩ := replay _ _ _ _ ran zs v fetch
    obtain ⟨r,b,w'⟩ := make v zs run (same.symm ▸ len)
    have done := First.unique b last
    subst u
    exact ⟨_,w',xs,lookup,.inr ⟨yes,_,zs,view,run.1,rfl⟩⟩

theorem baseline (child : Equal (Lookup.requirements m.child)) (checked : Checked m)
    (plan : m.Call → TracePlan)
    (same : ∀ c d, Public (m.data c) (m.data d) → plan c = plan d)
    (different : ∀ c s, m.stop c s → m.atClose c s → False)
    (dispatch : ∀ c, Dispatch m c (plan c)) : Equal (requirements m) := by
  have runs := fun c => fulfill m checked c (plan c) (different c) (dispatch c)
  have total : Total m := fun c => (runs c).1
  have allRuns : Every m := by
    intro c t run
    obtain ⟨es,w,_⟩ := (runs c).2 t run
    exact ⟨es,w⟩
  have results : Results m := by
    intro c t run
    obtain ⟨_,w⟩ := allRuns c t run
    exact ⟨w.result,w.frame⟩
  have rollback : Rollback m := fun c t run bad => bad (results c t run).1.1
  have independent : Independent m := by
    intro c d eq t u x y
    have a := (results c t x).1
    have b := (results d u y).1
    exact ⟨a.1.trans b.1.symm,fun addr v hit i hi =>
      (a.2.updated addr v hit i hi).trans (b.2.updated addr v (eq ▸ hit) i hi).symm⟩
  have obs {α : Type} (f : List Event → α) : Observation m f := by
    intro c d h t u x y
    obtain ⟨es,a,xs,rx,left⟩ := (runs c).2 t x
    obtain ⟨fs,b,ys,ry,right⟩ := (runs d).2 u y
    refine ⟨es,fs,a,b,?_⟩
    have hx := nestedTrace m child h.2.1 rx ry
    have hp := same c d h
    rcases left with ⟨no,ex⟩ | ⟨yes,s,l,pub,sch,ex⟩ <;>
      rcases right with ⟨skip,ey⟩ | ⟨active,v,r,view,sched,ey⟩
    · rw [ex,ey,hp,hx]
    · exact (no (h.2.2.1.mpr active)).elim
    · exact (skip (h.2.2.1.mp yes)).elim
    · have trace : ConnClose.Registered.sameTrace m.close := checked.publicControlAndAddresses
      have eq := trace s v l r (pub.trans ((h.2.2.2 yes).trans view.symm)) sch sched
      rw [ex,ey,hp,hx,eq]
  exact ⟨results,results,results,independent,rollback,⟨results,allRuns⟩,
    allRuns,⟨results,allRuns⟩,allRuns,allRuns,allRuns,⟨results,allRuns⟩,⟨results,allRuns⟩,
    ⟨Linked.registered p,child,checked,allRuns⟩,allRuns,allRuns,allRuns,⟨total,allRuns⟩,total,
    obs id,obs id,obs id,fun _ => obs _,⟨results,obs id⟩,fun _ => obs _,allRuns,allRuns,allRuns,allRuns⟩

end Quic.OnClose

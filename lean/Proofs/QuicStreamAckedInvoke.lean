import Proofs.QuicStreamAckedEdges

namespace Quic.StreamAcked.Registered

open Quic.Baseline (Equal Address)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (Interval active plan)
open Quic.RangesAdd.Registered (Model Entered Runs safe Layout Paired Terminates requirements)
open Quic.HeapAlloc (Bytes)

variable {pr : Profile} {f : Model pr} {l : Load pr} {c : f.Entry} {t : f.State}
variable {p : Buffers} {s : Nat} {r : Interval} {xs : List Interval} {m : Bytes}
variable {es fs : List Obs}

theorem InsertTrace.unique (child : Equal (requirements f)) {layout : Layout}
    (a : InsertTrace f layout r xs es) (b : InsertTrace f layout r xs fs) : es = fs := by
  obtain ⟨l,c,t,x,lc,qc,ec⟩ := a
  obtain ⟨k,d,u,y,ld,qd,ed⟩ := b
  have paired : Paired f fun _ _ a _ _ b _ => a = b := child.publicControlAndAddresses
  refine paired l k c d es fs t u x.entered y.entered (lc.trans ld.symm) ?_
    x.run y.run x.done y.done
  rw [lc]
  refine ⟨qd.trans qc.symm,?_,fun _ _ => ec.trans ed.symm⟩
  have len := congrArg List.length (ec.trans ed.symm)
  simp only [active,List.length_map,List.length_range] at len
  exact len

structure InsertResult (f : Model pr) (l : Load pr) (c : f.Entry)
    (p : Buffers) (s : Nat) (r : Interval) (xs : List Interval) (m : Bytes)
    (es : List Obs) (t : f.State) : Prop extends InsertRun f l c es t where
  trace : InsertTrace f (addLayout p s l) r xs es
  status : f.status t = (plan xs ⟨r,6⟩).1.toBitVec
  updated : View p (stateBytes (f.after c t) p) (add m s r)
  kept : ∀ a : Address, ¬ p.ram.Contains a → f.after c t a.toNat = f.before c a.toNat

theorem Handoff.invoke (child : Equal (requirements f))
    (h : Handoff pr p s (f.before c) m r xs) (layout : f.layout l c = addLayout p s l)
    (entered : Entered f l c) : ∃ es t, InsertResult f l c p s r xs m es t := by
  have total : Terminates f := child.terminationAndBounds
  obtain ⟨es,t,run,done⟩ := total.1 _ _ entered
  have a : InsertRun f l c es t :=
    ⟨entered,run,done,child.memoryBounds.1 _ _ _ _ entered run,
      total.2 _ _ _ _ entered run,child.callingConvention.2 _ _ _ _ entered run done⟩
  have output := child.referenceOutput.1 _ _ _ _ entered run done
  have status := child.referenceStatus _ _ _ _ entered run done
  dsimp only [RangesAdd.Registered.result] at status output
  rw [layout] at status output
  refine ⟨es,t,a,⟨l,c,t,a,layout,h.args,h.intervals⟩,?_,?_,?_⟩
  · exact status.trans (congrArg UInt64.toBitVec h.status)
  · rw [output]
    exact h.output
  · intro v outside
    apply child.memoryBounds.2 _ _ _ _ entered run done
    rw [layout]
    apply Classical.byContradiction
    intro fail
    apply outside
    apply h.listInside l v
    unfold RangesAdd.Registered.listLoan Quic.Baseline.Region.Contains
    dsimp only
    omega

end Quic.StreamAcked.Registered

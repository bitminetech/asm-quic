import Expected.QuicOnLossTimerPeriodReport
import Proofs.QuicOnLossTimerPeriodGeometry

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Equal)
open Quic.Put24.Contract (Profile)
open Quic.PTOPeriodUncapped.Registered (Target Public requirements)

theorem period_report {pr : PTOPeriodUncapped.Linked.Profile} {m : Target pr}
    (h : Equal (requirements pr m)) {q : PTOPeriodUncapped.Registered.Load pr}
    {s : m.State} {key : Public} (entry : m.entry q s) (pv : m.publicView s = key) :
    ∃ t : m.State, PeriodReport m key s (m.trace s) t := by
  obtain ⟨t,run,mem,ret⟩ := h.referenceOutput q s entry
  obtain ⟨_,_,_,size⟩ := h.terminationAndBounds q s entry
  subst key
  exact ⟨t,⟨q,entry⟩,rfl,rfl,run,size,h.memoryBounds s,mem,ret⟩

theorem report_same {pr : PTOPeriodUncapped.Linked.Profile} {m : Target pr}
    (h : Equal (requirements pr m)) {key : Public} {s s' t t' : m.State}
    {es es' : List PTOPeriodUncapped.Event} (r : PeriodReport m key s es t)
    (r' : PeriodReport m key s' es' t') : es = es' := by
  rw [r.trace,r'.trace]
  exact h.publicControlAndAddresses s s' (r.publicView.trans r'.publicView.symm)

def periodWords (p : Buffers) (m : HeapAlloc.Bytes) (x : Address) : PTOPeriodUncapped.PublicWords :=
  let r := (timers p m).recovery
  ⟨x,r.smooth,r.variance,r.delay,r.backoff⟩

theorem period_key_eq (pr : Profile) (p : Buffers) (v : PTOPeriodUncapped.PublicWords) :
    periodKey pr p v =
      ⟨p.child .period,p.resume pr 5,⟨p.connection,p.work pr,p.work pr + 8⟩,v,
        if pr.stack = 0 then none else some (p.childSP pr)⟩ := by
  cases pr <;> rfl

end Quic.OnLossTimer.Registered

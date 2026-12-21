import Expected.QuicConnTellConnCall

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.ConnHandle.Registered (Machine TraceEvent Footprint trace)

variable {p : Profile} {m : Machine p} {l : Load p} {s t : m.State} {es : List TraceEvent}

theorem connSiteKind (p : Profile) (closing : Bool) : (callSite (connSite p closing)).kind = .connHandle := by
  cases p <;> cases closing <;> decide +kernel

structure ConnResult (m : Machine p) (l : Load p) (s : m.State) (es : List TraceEvent)
    (t : m.State) : Prop where
  status : m.status t = some 0
  output : m.Output s t
  abi : m.returned l s t
  scope : Footprint p (m.publicKey l s)
  steps : es = trace p (m.publicKey l s)
  bound : es.length ≤ 13

theorem ConnHandleRun.finish (h : ConnHandleRun m l s es t) (verified : Equal m.Requirements) :
    ConnResult m l s es t := by
  have eq := verified.publicControlAndAddresses.1 l s es t h.entry h.ran
  refine ⟨verified.referenceStatus l s es t h.entry h.ran,
    verified.referenceOutput l s es t h.entry h.ran,
    verified.callingConvention.2 l s es t h.entry h.ran,
    verified.memoryBounds l s es t h.entry h.ran,eq,?_⟩
  rw [eq,trace,List.length_map]
  cases p <;> decide

theorem ConnHandleRun.total (verified : Equal m.Requirements) (start : m.admitted l s) :
    ∃ es t, ConnHandleRun m l s es t := by
  obtain ⟨t,run⟩ := verified.terminationAndBounds.1 l s start
  exact ⟨_,t,start,run⟩

theorem ConnHandleRun.paired {s' t' : m.State} {es' : List TraceEvent}
    (left : ConnHandleRun m l s es t) (right : ConnHandleRun m l s' es' t')
    (verified : Equal m.Requirements) (same : m.publicKey l s = m.publicKey l s') :
    es = es' := by
  rw [(left.finish verified).steps,(right.finish verified).steps,same]

end Quic.ConnTell.Registered

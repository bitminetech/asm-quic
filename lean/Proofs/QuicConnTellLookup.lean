import Expected.QuicConnTellLookupCall

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAt.Registered (Machine TraceEvent Footprint trace)

variable {p : Profile} {m : Machine p} {l : Load p} {s t : m.State} {es : List TraceEvent}

theorem lookupSiteKind (p : Profile) : (callSite (lookupSite p)).kind = .streamAt := by
  cases p <;> decide +kernel

structure LookupResult (m : Machine p) (l : Load p) (s : m.State) (es : List TraceEvent)
    (t : m.State) : Prop where
  status : m.status t = some 0
  output : m.Output s t
  abi : m.returned l s t
  scope : Footprint p (m.publicKey l s)
  steps : es = trace p (m.publicKey l s)
  bound : es.length ≤ 8

theorem StreamAtRun.finish (h : StreamAtRun m l s es t) (verified : Equal m.Requirements) :
    LookupResult m l s es t := by
  have eq := verified.publicControlAndAddresses.1 l s es t h.entry h.ran
  refine ⟨verified.referenceStatus l s es t h.entry h.ran,
    verified.referenceOutput l s es t h.entry h.ran,
    verified.callingConvention.2 l s es t h.entry h.ran,
    verified.memoryBounds l s es t h.entry h.ran,eq,?_⟩
  rw [eq]
  cases p <;> exact Nat.le_refl _

theorem StreamAtRun.total (verified : Equal m.Requirements) (start : m.admitted l s) :
    ∃ es t, StreamAtRun m l s es t := by
  obtain ⟨t,run⟩ := verified.terminationAndBounds.1 l s start
  exact ⟨_,t,start,run⟩

theorem StreamAtRun.paired {s' t' : m.State} {es' : List TraceEvent}
    (left : StreamAtRun m l s es t) (right : StreamAtRun m l s' es' t')
    (verified : Equal m.Requirements) (same : m.publicKey l s = m.publicKey l s') :
    es = es' := by
  rw [(left.finish verified).steps,(right.finish verified).steps,same]

end Quic.ConnTell.Registered

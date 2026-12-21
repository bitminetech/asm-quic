import Expected.QuicStreamTellExecution
import Expected.QuicStreamTellShared
import Expected.QuicStreamFreeContract
import Expected.QuicHeapFreeLinked

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

abbrev Dependencies := StreamFree.Registered.Calls

def releaseSite (p : Profile) : Site p := ⟨19,by cases p <;> decide⟩

def releaseArgs (p : Profile) (b : Buffers) (calls : Calls p) (deps : Dependencies p) :
    StreamFree.Registered.Buffers :=
  ⟨b.child .release,deps.send.actualEntry,deps.conn.actualEntry,deps.index.actualEntry,
    deps.slot.actualEntry,b.arena,cell p b (sharedOffset p),childSP p b,
    continuation (calls (releaseSite p)),b.extent⟩

structure ReleaseSpan (p : Profile) (b : Buffers) (calls : Calls p) (deps : Dependencies p) : Prop where
  linked : StreamFree.Registered.Resolved (calls (releaseSite p)) deps
  valid : ∀ r ∈ (releaseArgs p b calls deps).images p, r.Valid
  separate : ((releaseArgs p b calls deps).images p).Pairwise Region.Disjoint
  protectedData : ∀ r ∈ (releaseArgs p b calls deps).images p, ∀ v, r.Contains v → untouched p b v
  apart : ∀ r ∈ (releaseArgs p b calls deps).images p, (b.code p).Disjoint r

abbrev ReleaseLog := List Event

def withRelease {S : Type} (rest : Children S)
    (run : S → S → Prop) (cert : S → S → ReleaseLog → Prop) : Children S where
  Log := Sum ReleaseLog rest.Log
  run k s t := match k with
    | .release => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .release,.inl es => cert s t es
    | .release,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.StreamTell.Registered

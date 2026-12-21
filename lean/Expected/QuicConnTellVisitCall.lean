import Expected.QuicConnTellShared
import Expected.QuicConnTellExecution
import Expected.QuicConnTellRegions
import Expected.QuicStreamTellMachine
import Expected.QuicStreamTellRegions

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

def visitor (p : Profile) (b : Buffers) (ret : Address)
    (child : StreamTell.Registered.Callee → Address)
    (prior : List Nat) (x : Stream) (xs : List Stream) : StreamTell.Registered.Buffers :=
  ⟨b.child .streamTell,childSP p b,ret,b.arena,scratchAt p b 16,b.actions,scratchAt p b 40,
    b.extent,b.capacity,b.layout.focus prior x.index (xs.map Stream.index),child⟩

def visitSite (p : Profile) : Site p := ⟨6,by cases p <;> decide⟩

structure VisitLinks (p : Profile) where
  calls : StreamTell.Registered.Calls p
  child : StreamTell.Registered.Callee → Address
  inner : Load p
  deps : StreamTell.Registered.Dependencies p

def visitCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .streamTell,(StreamTell.Registered.fetchImage p).length⟩

def visitReturn {p : Profile} (calls : Calls p) := continuation (calls (visitSite p))

def VisitLinks.args {p : Profile} (z : VisitLinks p) (b : Buffers) (calls : Calls p)
    (prior : List Nat) (x : Stream) (xs : List Stream) :=
  visitor p b (visitReturn calls) z.child prior x xs

structure VisitSpan (p : Profile) (b : Buffers) (calls : Calls p) (z : VisitLinks p) : Prop where
  linked : StreamTell.Registered.Resolved (calls (visitSite p)) z.calls
  located : ∀ i, z.child (StreamTell.Registered.callSite i).kind = (z.calls i).actualEntry
  valid : (visitCode p b).Valid
  apart : (b.code p).Disjoint (visitCode p b)
  protectedData : ∀ v, (visitCode p b).Contains v → untouched p b v
  childReturns : ∀ k, StreamTell.Registered.used p k → z.child k ≠ visitReturn calls
  childEntry : ∀ k, StreamTell.Registered.used p k → ¬ (visitCode p b).Contains (z.child k)
  distinct : ∀ i j, StreamTell.Registered.used p i → StreamTell.Registered.used p j →
    z.child i = z.child j → i = j

abbrev VisitLog := StreamTell.Registered.Trace

def withVisit {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → VisitLog → Prop) : Children S where
  Log := Sum VisitLog rest.Log
  run k s t := match k with
    | .streamTell => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .streamTell,.inl es => cert s t es
    | .streamTell,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def visitWeight (es : VisitLog) := StreamTell.Registered.cost StreamTell.Registered.weight es

end Quic.ConnTell.Registered

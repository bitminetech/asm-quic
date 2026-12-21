import Expected.QuicStreamTellExecution
import Expected.QuicStreamTellShared
import Expected.QuicStreamFreeContract
import Expected.QuicHeapFreeLinked

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

def heapSite (p : Profile) : Site p := ⟨8,by cases p <;> decide⟩

def heapCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .heapFree,StreamFree.Registered.heapText p⟩

def releaseSlot : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 112
  | .linuxRV => 128
  | _ => 48

def heapArgs (p : Profile) (b : Buffers) (calls : Calls p) : HeapFree.Registered.Buffers :=
  ⟨b.child .heapFree,b.arena,cell p b (releaseSlot p),childSP p b,
    continuation (calls (heapSite p)),b.extent⟩

structure HeapSpan (p : Profile) (b : Buffers) : Prop where
  valid : (heapCode p b).Valid
  protectedData : ∀ v, (heapCode p b).Contains v → untouched p b v
  apart : (b.code p).Disjoint (heapCode p b)

abbrev HeapLog := List Event

def withHeap {S : Type} (rest : Children S)
    (run : S → S → Prop) (cert : S → S → HeapLog → Prop) : Children S where
  Log := Sum HeapLog rest.Log
  run k s t := match k with
    | .heapFree => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .heapFree,.inl es => cert s t es
    | .heapFree,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def heapCharge {α : Type} (charge : α → Nat) : Sum HeapLog α → Nat :=
  Sum.elim List.length charge

end Quic.StreamTell.Registered

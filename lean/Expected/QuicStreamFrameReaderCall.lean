import Expected.QuicStreamFrameLength
import Expected.QuicStreamFrameData

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

abbrev ReaderLog := List StreamRead.Access

def withReader {S : Type} (rest : Children S) (run : S → S → ReaderLog → Prop)
    (cert : S → S → ReaderLog → Prop) : Children S where
  Log := Sum ReaderLog rest.Log
  run k s t := match k with
    | .payload => ∃ es, run s t es
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .payload,.inl es => cert s t es
    | .payload,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def readerCharge {α : Type} (charge : α → Nat) : Sum ReaderLog α → Nat :=
  Sum.elim List.length charge

def visibleHeader (b : Buffers) (pub : Nat → Prop) (i : Nat) :=
  pub i ∧ StreamRead.headerFits b.q.arena i

structure ReaderText (p : Profile) (b : Buffers) : Prop where
  valid : (readerCode p b).Valid
  stack : (b.stack p).Disjoint (readerCode p b)
  output : b.wire.Disjoint (readerCode p b)
  separate : (b.code p).Disjoint (readerCode p b)

def readerCert (p : Profile) (b : Buffers) (es : ReaderLog) :=
  ∃ fit : representable b.q, reachesReader b.q fit ∧
    es.length ≤ StreamRead.workBound (readerKey p b fit) ∧
    ∀ e ∈ es, StreamRead.Safe p (readerKey p b fit) e

end Quic.StreamFrame.Registered

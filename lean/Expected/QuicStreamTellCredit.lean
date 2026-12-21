import Expected.QuicStreamTellExecution
import Expected.QuicStreamTellShared
import Expected.QuicStreamCreditBaseline

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

def creditSite (p : Profile) : Site p := ⟨18,by cases p <;> decide⟩

def creditCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .credit,StreamCredit.imageExtent p⟩

def creditArgs (b : Buffers) : StreamCredit.Buffers :=
  ⟨b.arena+16,b.connection,b.stream⟩

def creditKey (p : Profile) (b : Buffers) (calls : Calls p) (q : Request) (s : State) :
    StreamCredit.Public :=
  ⟨b.child .credit,continuation (calls (creditSite p)),childSP p b,creditArgs b,s.credit,q.windows⟩

structure CreditSpan (p : Profile) (b : Buffers) : Prop where
  valid : (creditCode p b).Valid
  protectedData : ∀ v, (creditCode p b).Contains v → untouched p b v
  apart : (b.code p).Disjoint (creditCode p b)

abbrev CreditLog := List StreamCredit.Access

def withCredit {S : Type} (rest : Children S)
    (run : S → S → Prop) (cert : S → S → CreditLog → Prop) : Children S where
  Log := Sum CreditLog rest.Log
  run k s t := match k with
    | .credit => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .credit,.inl es => cert s t es
    | .credit,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

end Quic.StreamTell.Registered

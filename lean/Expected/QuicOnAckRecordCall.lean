import Expected.QuicOnAckExecution
import Expected.QuicRecordAtContract

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

abbrev RecordLog := List RecordAt.Registered.TraceEvent

def withRecord {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → RecordLog → Prop) : Children S where
  Log := Sum RecordLog rest.Log
  run k s t := match k with
    | .recordAt => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .recordAt,.inl es => cert s t es
    | .recordAt,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def recordCharge {α : Type} (charge : α → Nat) : Sum RecordLog α → Nat :=
  Sum.elim List.length charge

end Quic.OnAck.Registered

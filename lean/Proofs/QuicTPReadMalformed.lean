import Proofs.QuicTPReadCharge
import Expected.QuicTPReadRegions

namespace Quic.TPRead.Registered

open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc (Bytes)
open Quic.Baseline

variable {wire : Wire} {m t : Bytes}

theorem badField (ne : wire ≠ []) (bad : field wire = none) (c : Context) (fuel : Nat) (q : Pending) :
    parse c fuel q wire = none := by
  cases wire with
  | nil => contradiction
  | cons b xs =>
    cases fuel with
    | zero => rfl
    | succ k => rw [parse,bad];rfl

theorem badTag (bad : (Varint.decodeList wire).toOption = none) :
    decodedStatus wire = 2 ∧ field wire = none := by
  rw [decodedStatus,field,bad]
  exact ⟨rfl,rfl⟩

theorem rejectOutcome (ne : wire ≠ []) (bad : field wire = none)
    (eq : ∀ i < extent, t i = m i) : outcome m t wire 8 := by
  rw [outcome,reference,after,badField ne bad]
  exact ⟨rfl,eq⟩

end Quic.TPRead.Registered

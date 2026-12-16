import Reference.QuicDiscardSpace

namespace Quic.Confirm

open Quic.DropSpaceRecords (Bytes readWord writeWord)
open Quic.DiscardSpace (Same Release)

def handshake (c : Nat) : Bytes :=
  writeWord (writeWord (fun _ => 0) 0 c) 8 1

def confirm (state : Bytes) (c : Nat) :=
  writeWord state (c + 72) (readWord state (c + 72) ||| 8)

/-- A client receiving HANDSHAKE_DONE confirms the handshake, discards
    Handshake keys, then relinquishes TLS storage (RFC 9001 §§4.1, 4.9). -/
def Result (n : Nat) (state arg out : Bytes) : Prop :=
  let c := readWord arg 0
  ∃ marked raw dropped released,
    Same n marked (confirm state c) ∧
    Same 16 raw (handshake c) ∧
    DiscardSpace.Result n marked raw dropped ∧
    Release n dropped (readWord state (c + 2032)) released ∧
    Same n out (writeWord released (c + 2032) 0)

def status : BitVec 64 := 0

end Quic.Confirm

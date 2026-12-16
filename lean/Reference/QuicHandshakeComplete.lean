import Reference.QuicConfirm

namespace Quic.HandshakeComplete

open Quic.DropSpaceRecords (Bytes readWord writeWord)
open Quic.DiscardSpace (Same)

def server (state : Bytes) (c : Nat) := readWord state (c + 16) ≠ 0

instance (m : Bytes) (c : Nat) : Decidable (server m c) := by
  unfold server
  infer_instance

/-- RFC 9001 §4.1. Both roles make CONNECTED pending. Only a server
    confirms immediately and schedules HANDSHAKE_DONE. -/
def activate (state : Bytes) (c : Nat) : Bytes :=
  let tls := readWord state (c + 2032)
  let completed := readWord state (c + 72) ||| 18
  let flags := if server state c then completed ||| 72 else completed
  let staged := writeWord state tls 9
  writeWord (writeWord staged (c + 72) flags) (c + 8) 2

def Result (n : Nat) (state arg out : Bytes) : Prop :=
  let c := readWord arg 0
  if server state c then
    ∃ active raw, Same n active (activate state c) ∧
      Same 16 raw (Confirm.handshake c) ∧ DiscardSpace.Result n active raw out
  else Same n out (activate state c)

def status : BitVec 64 := 0

end Quic.HandshakeComplete

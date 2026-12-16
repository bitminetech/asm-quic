import Reference.QuicRefStream
import Reference.QuicStreamResetAcked
import Reference.QuicStreamAcked

namespace Quic.RefAcked

open Quic.HeapAlloc (Bytes readLE)
open Quic.RangesAdd (readWord)

/-- The sent-ring format is local to asm-quic. Bytes 8..13 hold the
    original offset, and bytes 14..15 the data length (include/state.inc).
    Neither the upper seven flag bits nor the packet space affect an ACK. -/
def streamRequest (m : Bytes) (ref slot : Nat) : StreamAcked.Request :=
  ⟨slot, BitVec.ofNat 64 (readLE m (ref+8) 6),
    BitVec.ofNat 64 (readLE m (ref+14) 2), BitVec.ofNat 64 ((m (ref+1)).toNat % 2)⟩

def slotWords (m : Bytes) (off : BitVec 64) : BitVec 32 × BitVec 32 :=
  (BitVec.ofNat 32 (readLE m (off.toNat+4) 4), BitVec.ofNat 32 (readLE m off.toNat 4))

def lookup (m : Bytes) (ref : Nat) : BitVec 64 :=
  RefStream.result (readWord m 928) (readWord m 936)
    (BitVec.ofNat 32 (readLE m (ref+4) 4)) (BitVec.ofNat 16 (readLE m (ref+2) 2))
    (slotWords m)

inductive Action where
  | ignore
  | stream (q : StreamAcked.Request)
  | reset (slot : Nat)

/-- RFC 9000 §3.1, RFC 9002 §6 and the frame reference requirements.
    A stale generation cannot acknowledge data in a reused slot. -/
def action (m : Bytes) (ref : Nat) : Action :=
  let tag := m ref
  if tag = 2 ∨ tag = 7 then
    let slot := lookup m ref
    if slot = 0 then .ignore
    else if tag = 7 then .reset slot.toNat
    else .stream (streamRequest m ref slot.toNat)
  else .ignore

def resetSlot (m : Bytes) (slot : Nat) : Bytes :=
  let flags := StreamAdvance.flagsField slot
  (HeapAlloc.Write.mk flags 8 (StreamResetAcked.mark (readWord m flags)).toNat).apply m

def Result (extent ref : Nat) (m : Bytes) (queue released : List Nat) (out : Bytes) : Prop :=
  match action m ref with
  | .ignore => released = [] ∧ out = m
  | .reset slot => released = [] ∧ out = resetSlot m slot
  | .stream q => StreamAcked.Result extent q m queue released out

def status : BitVec 64 := 0

end Quic.RefAcked

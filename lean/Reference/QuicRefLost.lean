import Reference.QuicRefAcked
import Reference.QuicRecordGone
import Reference.QuicStreamLost

namespace Quic.RefLost

open Quic.HeapAlloc (Bytes readLE)
open Quic.RangesAdd (readWord)
open Quic.RefAcked (lookup)

/-- The QRL request is three aligned little-endian words. All offsets are
    relative to the node, including the frame in the retired record. -/
structure Request where
  ref : BitVec 64
  conn : BitVec 64
  space : BitVec 64
  deriving DecidableEq, Repr

def requestAt (m : Bytes) (p : Nat) : Request :=
  ⟨readWord m p,readWord m (p+8),readWord m (p+16)⟩

def Request.spaceBase (r : Request) :=
  r.conn.toNat + RecordGone.spaceOffset r.space.toNat

def first (m : Bytes) (ref : Nat) := BitVec.ofNat 64 (readLE m (ref+8) 6)

def lossRequest (m : Bytes) (ref : Nat) : StreamLost.Request :=
  let start := first m ref
  let length := BitVec.ofNat 64 (readLE m (ref+14) 2)
  ⟨start,start + length,BitVec.ofNat 64 ((m (ref+1)).toNat % 2)⟩

inductive Action where
  | ignore
  | word (offset : Nat) (value : BitVec 64)
  | stream (slot : Nat) (range : StreamLost.Request)
  deriving DecidableEq

def setFlag (m : Bytes) (base : Nat) (mask : BitVec 64) :=
  Action.word base (readWord m base ||| mask)

/-- RFC 9000 §13.3 and RFC 9002 §6. The tag layout, pending flags,
    generation check and discarded-space policy are local to asm-quic.
    Retransmit CRYPTO from the earliest outstanding offset. -/
def action (m : Bytes) (r : Request) : Action :=
  let ref := r.ref.toNat
  let flags := r.conn.toNat + 72
  let slot := lookup m ref
  match (m ref).toNat with
  | 1 =>
    let p := r.spaceBase
    if (readWord m p).getLsbD 2 then .ignore
    else
      let sent := readWord m (p+384)
      let start := first m ref
      .word (p+384) (if start < sent then start else sent)
  | 2 => if slot = 0 then .ignore else .stream slot.toNat (lossRequest m ref)
  | 3 => setFlag m flags 128
  | 4 => if slot = 0 then .ignore else setFlag m (slot.toNat+48) 4096
  | 5 => setFlag m flags 256
  | 6 => setFlag m flags 64
  | 7 => if slot = 0 then .ignore else setFlag m (slot.toNat+48) 512
  | 8 => if slot = 0 then .ignore else setFlag m (slot.toNat+48) 1024
  | 9 => .word (r.conn.toNat+224) (BitVec.ofNat 64 (readLE m (ref+8) 8))
  | _ => .ignore

def update (m : Bytes) (r : Request) : Bytes :=
  match action m r with
  | .ignore => m
  | .word off value => StreamLost.writeWord m off value
  | .stream slot q => StreamLost.update m slot (StreamLost.stateAt m slot) q

def status : BitVec 64 := 0

def reference (state input : Bytes) := (status, update state (requestAt input 0))

end Quic.RefLost

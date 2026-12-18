import Reference.QuicStreamFind
import Reference.QuicStreamNew
import EthLib.Networking.Quic.Frame

namespace Quic.PeerStream

open Quic.HeapAlloc
open EthLib.Networking.Quic

abbrev Layout := StreamNew.Layout

/-- The arena and stream layouts are pinned at asm-quic 126c4bfaf5b5982ca73592d36fcd19a147b4d230.
    ETHLIB supplies the wire ID and MAX_STREAMS validity rule. The local directory,
    opening history and allocation policy belong to the transport implementation. -/
structure Input (l : Layout) (extent : Nat) (m : Bytes) (xs : List Nat) (id : Varint) : Prop where
  bounds : StreamFree.Bounds l.base extent
  header : StreamFree.Header l.base m
  distinct : xs.Nodup
  chain : StreamFree.Links l.base m l.base.root xs
  role : readLE m (l.base.conn + 16) 8 < 2
  localCount : readLE m (l.base.conn + 2152) 8 ≤ 2^60
  peerCount : readLE m (l.base.conn + 2160) 8 ≤ readLE m (l.base.conn + 2168) 8
  limit : ∃ v : Varint, v.val = readLE m (l.base.conn + 2168) 8 ∧
    (Frame.Frame.maxStreams false v).Valid

structure Outcome where
  arena : Bytes
  error : Nat
  offset : Nat

def slots (l : Layout) (m : Bytes) (xs : List Nat) : List StreamFind.Slot :=
  xs.map fun i => ⟨BitVec.ofNat 64 i, BitVec.ofNat 64 (readLE m (l.base.slot i + 32) 8)⟩

def child (l : Layout) (initiator ordinal : Nat) : StreamNew.Request :=
  ⟨l.base.conn, 4 * ordinal + initiator, 0⟩

def add (l : Layout) (m : Bytes) (initiator ordinal i : Nat) : Bytes :=
  let writes := StreamNew.fields l m (child l initiator ordinal) i
  let opened := writes.foldl (fun b w => w.apply b) (StreamNew.reserve l m i)
  (Write.mk (l.base.conn + 2160) 8 (ordinal + 1)).apply opened

/-- RFC 9000 sections 2.1 and 3.2. Open all missing streams, including the
    requested one. The counter records exactly the prefix that was installed.
    On exhaustion earlier allocations stand and the caller gets INTERNAL_ERROR. -/
def openThrough (l : Layout) (initiator : Nat) (m : Bytes) (ordinal : Nat) (later : Nat) :
    Outcome :=
  match StreamNew.selected l m with
  | none => ⟨m, 1, 0⟩
  | some d =>
    let i := d / StreamAt.stride
    let next := add l m initiator ordinal i
    match later with
    | 0 => ⟨next, 0, l.base.slot i⟩
    | n + 1 => openThrough l initiator next (ordinal + 1) n

/-- RFC 9000 sections 2.1 and 4.6. This endpoint advertises no
    unidirectional streams. A missing previously opened ID is ignored. -/
def missing (l : Layout) (m : Bytes) (id : Nat) : Outcome :=
  let ordinal := id / 4
  let initiator := id % 2
  let opened := readLE m (l.base.conn + 2160) 8
  if initiator = readLE m (l.base.conn + 16) 8 then
    ⟨m, if ordinal < readLE m (l.base.conn + 2152) 8 then 0 else 5, 0⟩
  else if readLE m (l.base.conn + 2168) 8 ≤ ordinal then ⟨m, 4, 0⟩
  else if ordinal < opened then ⟨m, 0, 0⟩
  else openThrough l initiator m opened (ordinal - opened)

def reference (l : Layout) (m : Bytes) (xs : List Nat) (id : Varint) : Outcome :=
  if 2 ≤ id.val % 4 then ⟨m, 4, 0⟩
  else
    match StreamFind.first (BitVec.ofNat 64 id.val) (slots l m xs) with
    | some s => ⟨m, 0, l.base.slot s.index.toNat⟩
    | none => missing l m id.val

end Quic.PeerStream

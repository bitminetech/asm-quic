import Reference.QuicOnStreamFrame

namespace Quic.FrameStream

open EthLib.Networking.Quic
open Quic.HeapAlloc (Bytes)

/-- The cursor is measured from the aligned packet base. The caller
has already consumed the type and checked the packet number space. -/
structure Request where
  conn : Nat
  first : Nat
  stop : Nat
  kind : Nat

structure Header where
  id : Varint
  offset : Nat
  cursor : Nat
  count : Nat
  fin : Bool
  deriving DecidableEq

def Header.next (h : Header) := h.cursor + h.count
def Header.skip (h : Header) := h.cursor % 8
def Header.base (h : Header) := h.cursor - h.skip
def Header.size (h : Header) : OnStreamFrame.Span :=
  ⟨h.offset,h.count,h.skip,if h.fin then 1 else 0⟩

/-- ETHLIB's body parser accepts non-minimal integer encodings. A decoded
range with an excessive exclusive end goes to the transport handler,
which reports FLOW_CONTROL_ERROR under RFC 9000 §19.8. -/
def parse (stop kind : Nat) (wire : List UInt8) : Option Header :=
  match Frame.decodeBody kind wire with
  | .ok (.stream id off _ fin data, rest) =>
    some ⟨id,(off.map Fin.val).getD 0,stop-rest.length-data.size,data.size,fin⟩
  | _ => none

structure Result where
  arena : Bytes
  status : Nat
  error : Nat
  next : Nat

def wire (q : Request) (packet : Bytes) :=
  (List.range (q.stop-q.first)).map fun i => packet (q.first+i)

def applyFrame (n : Nat) (l : PeerStream.Layout) (state packet : Bytes)
    (directory nodes : List Nat) (h : Header) : Result :=
  let out := OnStreamFrame.reference n (h.skip+h.count) l state directory h.id h.size nodes
    (fun i => packet (h.base+i))
  ⟨out.arena,0,out.error,h.next⟩

def reference (n : Nat) (l : PeerStream.Layout) (state packet : Bytes)
    (directory nodes : List Nat) (q : Request) : Result :=
  match parse q.stop q.kind (wire q packet) with
  | none => ⟨state,2,0,0⟩
  | some h => applyFrame n l state packet directory nodes h

end Quic.FrameStream

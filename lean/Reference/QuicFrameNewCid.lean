import EthLib.Networking.Quic.Frame
import Reference.QuicHeapAlloc

namespace Quic.FrameNewCid

open EthLib.Networking.Quic
open Quic.HeapAlloc (Bytes readLE Write)

structure Request where
  conn : Nat
  first : Nat
  stop : Nat
  kind : Nat
  deriving DecidableEq

structure Header where
  seq : Nat
  prior : Nat
  cid : List UInt8
  token : List UInt8
  next : Nat
  deriving DecidableEq

/-- The caller consumed type 0x18. ETHLIB separates parsing from the
format constraints in section 19.15 of RFC 9000. -/
def parse (stop : Nat) (wire : List UInt8) : Option Header :=
  match Frame.decodeBody 24 wire with
  | .ok (.newConnectionId seq prior cid token, rest) =>
    if (Frame.Frame.newConnectionId seq prior cid token).Valid then
      some ⟨seq.val, prior.val, cid.data.toList, token.toList, stop - rest.length⟩
    else none
  | _ => none

/-- State offsets in include/state.inc relative to a connection slot. -/
def flags : Nat := 72
def current : Nat := 104
def spare : Nat := 160
def floorOffset : Nat := 216
def pending : Nat := 224
def absent : Nat := 2^64 - 1
def resetToken : Nat := 65536

structure Controls where
  length : Nat
  inUse : Nat
  extra : Nat
  floor : Nat
  queued : Nat
  deriving DecidableEq

def controls (state : Bytes) (base : Nat) : Controls :=
  ⟨readLE state (base + current) 8, readLE state (base + current + 32) 8,
   readLE state (base + spare + 32) 8, readLE state (base + floorOffset) 8,
   readLE state (base + pending) 8⟩

/-- A promoted ID carries its original reset token. -/
inductive Action where
  | keep
  | installCurrent
  | installSpare
  | promote
  | promoteAndFill
  | clearSpare
  deriving DecidableEq

inductive Decision where
  | reject (code : Nat)
  | accept (floor queued : Nat) (action : Action)
  deriving DecidableEq

/-- One outstanding retirement can be queued for transmission in the
slot. Never overwrite a different queued retirement (RFC 9000 §5.1.2). -/
def retire (c : Controls) (floor id : Nat) (action : Action) : Decision :=
  if c.queued = absent ∨ c.queued = id then .accept floor id action else .reject 9

/-- Receive policy for an active_connection_id_limit of two. Retire
before admitting a new sequence. A repeated sequence can advance the
floor even when the ID is already known. -/
def decideFrame (c : Controls) (seq prior : Nat) : Decision :=
  let f := max c.floor prior
  if c.length = 0 then .reject 10
  else if seq < f then retire c f seq .keep
  else if c.inUse < f then
    if c.extra < f then .reject 9
    else if c.extra = absent then retire c f c.inUse .installCurrent
    else if seq = c.extra then retire c f c.inUse .promote
    else retire c f c.inUse .promoteAndFill
  else if c.extra < f then
    retire c f c.extra (if seq = c.inUse then .clearSpare else .installSpare)
  else if seq = c.inUse ∨ seq = c.extra then .accept f c.queued .keep
  else if c.extra = absent then .accept f c.queued .installSpare
  else .reject 9

def putWord (state : Bytes) (pos value : Nat) : Bytes :=
  (Write.mk pos 8 value).apply state

def record (h : Header) : List UInt8 :=
  (EthLib.Base.ByteOrder.toLE 8 h.cid.length).toList ++
    h.cid ++ List.replicate (24 - h.cid.length) 0 ++
    (EthLib.Base.ByteOrder.toLE 8 h.seq).toList ++ h.token

def place (s : Bytes) (dst : Nat) (data : List UInt8) : Bytes :=
  fun i => if dst ≤ i ∧ i < dst + data.length then data[i-dst]?.getD 0 else s i

def activate (s : Bytes) (base : Nat) : Bytes :=
  putWord s (base + flags) (readLE s (base + flags) 8 ||| resetToken)

def commit (s : Bytes) (base : Nat) (h : Header) (floor queued : Nat) (a : Action) : Bytes :=
  let t := putWord (putWord s (base + floorOffset) floor) (base + pending) queued
  let promote := activate (place t (base + current)
    (List.ofFn fun i : Fin 56 => s (base + spare + i.val))) base
  match a with
  | .keep => t
  | .installCurrent => activate (place t (base + current) (record h)) base
  | .installSpare => place t (base + spare) (record h)
  | .promote => putWord promote (base + spare + 32) absent
  | .promoteAndFill => place promote (base + spare) (record h)
  | .clearSpare => putWord t (base + spare + 32) absent

structure Result where
  arena : Bytes
  status : Nat
  error : Nat
  next : Nat

def wire (q : Request) (packet : Bytes) :=
  (List.range (q.stop - q.first)).map fun i => packet (q.first + i)

def applyFrame (state : Bytes) (base : Nat) (h : Header) : Result :=
  match decideFrame (controls state base) h.seq h.prior with
  | .reject code => ⟨state, 0, code, h.next⟩
  | .accept f r a => ⟨commit state base h f r a, 0, 0, h.next⟩

def reference (state packet : Bytes) (q : Request) : Result :=
  match parse q.stop (wire q packet) with
  | some h => applyFrame state q.conn h
  | none => ⟨state, 2, 0, 0⟩

end Quic.FrameNewCid

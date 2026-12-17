import Reference.QuicShellSockaddr

/- Synchronous sendto on the pinned UDP profiles in docs/formal/shell-udp.md. -/
namespace Quic.ShellSend
open Quic.ShellSockaddr (Family OS nativeAddress nativeLength)

abbrev Word := BitVec 64

structure Peer where
  family : Family
  port : BitVec 16
  ip : Vector UInt8 16

structure Packet where
  socket : Word
  peer : Peer
  payload : List (BitVec 8)

inductive Body where
  | send (packet : Packet)
  | other (kind : Word)

structure Row where
  size : Nat
  body : Body

def Body.kind : Body → Word
  | .send _ => 1
  | .other k => k

/-- Projection of a well-formed step action onto the fields the shell consumes.
    A skipped action only needs a readable header. -/
def Row.Valid (r : Row) : Prop :=
  16 ≤ r.size ∧ r.size % 8 = 0 ∧ match r.body with
    | .other k => k ≠ 1
    | .send d => 64 + d.payload.length ≤ r.size ∧ d.payload.length < 2^31

def occupied : List Row → Nat
  | [] => 0
  | r :: rs => r.size + occupied rs

structure Input where
  sockets : List Word
  offset : Nat
  rows : List Row

def Input.Valid (os : OS) (extent : Nat) (w : Input) :=
  w.sockets.length ≤ 4 ∧ w.sockets.Nodup ∧
  (∀ fd ∈ w.sockets, if os = .windows then fd ≠ -1 else fd.toNat < 2^31) ∧
  24 ≤ w.offset ∧ w.offset % 8 = 0 ∧ w.offset + occupied w.rows ≤ extent ∧
  ∀ r ∈ w.rows, r.Valid

def flags : OS → Word
  | .linux => 0x40
  | .macos => 0x80
  | .windows => 0

structure Request where
  fd : Word
  data : List (BitVec 8)
  options : Word
  destination : List UInt8

def request (os : OS) (fd : Word) (d : Packet) : Request :=
  let p := d.peer
  ⟨fd,d.payload,flags os,(nativeAddress os p.family p.port p.ip).take (nativeLength p.family)⟩

def issue (os : OS) (fds : List Word) (r : Row) : Option Request :=
  match r.body with
  | .other _ => none
  | .send d => fds[d.socket.toNat]?.map fun fd => request os fd d

/-- A failed or successful OS completion consumes one request. Neither
    outcome changes which action comes next. -/
def requests (os : OS) (w : Input) := w.rows.filterMap (issue os w.sockets)

def result (w : Input) : Word × Input := (0,w)

end Quic.ShellSend

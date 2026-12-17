import Expected.QuicShellUDPImage
import Reference.QuicShellSend
import Requirements.QuicShellSockaddr

namespace Quic.ShellUDP
open Quic.Baseline
open Quic.ShellSockaddr (OS Family)
open Quic.ShellSend (Input Row Packet Request occupied request)

inductive Query where
  | encode (row : Nat) (family : Family)
  | sendto (row : Nat) (args : Request)

def Query.effect : Query → Option Request
  | .encode .. => none
  | .sendto _ args => some args

namespace Send

def calls (os : OS) (fds : List Word) (off : Nat) (r : Row) : List Query :=
  match r.body with
  | .other _ => []
  | .send d => match fds[d.socket.toNat]? with
    | none => []
    | some fd => [.encode off d.peer.family,.sendto off (request os fd d)]

def script (os : OS) (fds : List Word) : Nat → List Row → List Query
  | _, [] => []
  | off, r :: rs => calls os fds off r ++ script os fds (off+r.size) rs

/-- The trace distinguishes the short skip, the unknown-socket skip and
    an actual send. Skipped action bytes stay private. -/
inductive Choice where
  | skip | unknown | transmit (index : Nat) (family : Family) (args : Request)

def choice (os : OS) (fds : List Word) (r : Row) : Choice :=
  match r.body with
  | .other _ => .skip
  | .send d => match fds[d.socket.toNat]? with
    | none => .unknown
    | some fd => .transmit d.socket.toNat d.peer.family (request os fd d)

def view (os : OS) (w : Input) :=
  (w.offset,w.rows.map fun r => (r.size,choice os w.sockets r))

structure Reader where
  word : Address → Option Word
  byteAt : Address → BitVec 8

structure PacketAt (mem : Reader) (v : Address) (d : Packet) : Prop where
  socket : mem.word (v+16) = some d.socket
  family : mem.word (v+24) = some (BitVec.ofNat 64 d.peer.family.portableCode)
  port : mem.word (v+32) = some (d.peer.port.zeroExtend 64)
  portBytes : ShellSockaddr.portAt mem.byteAt (v+24) = d.peer.port
  address : ShellSockaddr.ipAt mem.byteAt (v+24) = d.peer.ip
  count : mem.word (v+56) = some (BitVec.ofNat 64 d.payload.length)
  payload : ∀ i (hi : i < d.payload.length), mem.byteAt (plus (v+64) i) = d.payload[i]

structure RowAt (mem : Reader) (v : Address) (r : Row) : Prop where
  size : mem.word v = some (BitVec.ofNat 64 r.size)
  kind : mem.word (v+8) = some r.body.kind
  send : ∀ d, r.body = .send d → PacketAt mem v d

def Rows (mem : Reader) (p : Key) : Nat → List Row → Prop
  | _, [] => True
  | off, r :: rs => RowAt mem (plus p.list off) r ∧ Rows mem p (off+r.size) rs

structure Inputs (os : OS) (mem : Reader) (p : Key) (w : Input) : Prop where
  valid : w.Valid os p.extent
  header : mem.word p.list = some (BitVec.ofNat 64 p.extent)
  offset : mem.word (p.list+8) = some (BitVec.ofNat 64 w.offset)
  used : mem.word (p.list+16) = some (BitVec.ofNat 64 (occupied w.rows))
  entries : Rows mem p w.offset w.rows
  count : mem.word (p.arg+8) = some (BitVec.ofNat 64 w.sockets.length)
  handles : ∀ i (hi : i < w.sockets.length),
    mem.word (plus p.arg (16+40*i)) = some w.sockets[i]

end Send
end Quic.ShellUDP

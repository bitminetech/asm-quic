import Reference.QuicShellAddress

/- Nonblocking UDP receive on the profiles pinned in docs/formal/shell-udp.md.
   Replies are indexed by calls, so a sequence of zero-length datagrams
   is allowed even when the socket never becomes empty. -/
namespace Quic.ShellReceive
open Quic.ShellSockaddr (Family OS)

abbrev Word := BitVec 64

structure Input where
  sockets : List Word
  offset : Nat
  used : Nat

def Input.Valid (os : OS) (extent : Nat) (w : Input) :=
  w.sockets.length ≤ 4 ∧ w.sockets.Nodup ∧
  (∀ fd ∈ w.sockets, if os = .windows then fd ≠ -1 else fd.toNat < 2^31) ∧
  24 ≤ w.offset ∧ w.offset % 8 = 0 ∧ w.used % 8 = 0 ∧ w.offset + w.used ≤ extent

structure Datagram where
  family : Family
  source : Nat → BitVec 8
  payload : List (BitVec 8)
  fits : payload.length ≤ 2048

/-- Only the source port and IP bytes are semantically relevant here.
    Native family validation is part of the provider boundary. -/
def Datagram.peer (d : Datagram) (i : Nat) :=
  ShellAddress.expectedByte d.family ⟨0,0⟩ (fun x => d.source x.toNat) i

def Datagram.size (d : Datagram) := (64 + d.payload.length + 7) / 8 * 8

inductive Reply where
  | error
  | received (d : Datagram)

abbrev Replies := Nat → Reply

structure Request where
  fd : Word
  capacity : Nat
  flags : Word
  addressRoom : Nat

def request (os : OS) (fd : Word) : Request :=
  ⟨fd,2048,match os with
    | .windows => 0
    | .macos => 0x80
    | .linux => 0x40,32⟩

structure Attempt where
  socket : Nat
  fd : Word
  atByte : Nat
  reply : Reply

def Attempt.bytes (a : Attempt) :=
  match a.reply with
  | .error => 0
  | .received d => d.size

def growth : List Attempt → Nat
  | [] => 0
  | a :: rest => a.bytes + growth rest

/-- Each success consumes at least a header. Each error advances to a
    different socket, including EAGAIN and WSAEMSGSIZE. -/
def drain (extent : Nat) (replies : Replies) (call socket off : Nat)
    (fds : List Word) : List Attempt :=
  match fds with
  | [] => []
  | fd :: rest =>
    if h : off + 2112 ≤ extent then
      match replies call with
      | .error => ⟨socket,fd,off,.error⟩ ::
          drain extent replies (call+1) (socket+1) off rest
      | .received d => ⟨socket,fd,off,.received d⟩ ::
          drain extent replies (call+1) socket (off+d.size) (fd :: rest)
    else []
termination_by (extent - off) / 64 + fds.length
decreasing_by
  · simp
  · have sz : 64 ≤ d.size := by unfold Datagram.size; omega
    simp only [List.length_cons]
    omega

def attempts (extent : Nat) (w : Input) (replies : Replies) :=
  drain extent replies 0 0 (w.offset+w.used) w.sockets

def result (extent : Nat) (w : Input) (replies : Replies) : Word × Nat :=
  (0,w.used + growth (attempts extent w replies))

end Quic.ShellReceive

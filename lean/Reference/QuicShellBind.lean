import Reference.QuicShellSend
import Reference.QuicShellAddress
import Reference.QuicShellClose
import Reference.QuicShellFcntl
import Reference.QuicWinsock

/- Synchronous UDP acquisition. See docs/formal/shell-bind.md for the
   platform pins and docs/reference/shell.md for the result union. -/
namespace Quic.ShellBind
open Quic.ShellSockaddr (Family OS nativeFamily nativeLength nativeAddress)
open Quic.ShellSend (Peer)

abbrev Word := BitVec 64

structure Input where
  sockets : List Word
  address : Peer

def validHandle (os : OS) (fd : Word) :=
  if os = .windows then fd ≠ -1 else fd.toNat < 2^31

def Input.Valid (os : OS) (w : Input) :=
  w.sockets.length ≤ 4 ∧ w.sockets.Nodup ∧ ∀ fd ∈ w.sockets, validHandle os fd

def closeOS : OS → ShellClose.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

/-- Provider replies at distinct operations. An unissued operation consumes
    no reply. The socket result is normalized at the platform boundary. -/
structure Replies where
  startup : BitVec 32
  socket : Option Word
  nonblock : BitVec 32
  cloexec : BitVec 32
  reset : BitVec 32
  only : Word
  receiveBuffer : Word
  sendBuffer : Word
  bind : Word
  name : Word
  source : Nat → BitVec 8
  release : ShellClose.Answers

structure Allowed (os : OS) (w : Input) (e : Replies) : Prop where
  acquired : ∀ fd, e.socket = some fd → validHandle os fd ∧ fd ∉ w.sockets
  nonblock : os ≠ .linux → ShellFcntl.Allowed e.nonblock
  cloexec : os = .macos → ShellFcntl.Allowed e.cloexec
  reset : os = .windows → Winsock.Allowed .reset e.reset
  only : ShellClose.Allowed (closeOS os) e.only
  receiveBuffer : ShellClose.Allowed (closeOS os) e.receiveBuffer
  sendBuffer : ShellClose.Allowed (closeOS os) e.sendBuffer
  bind : ShellClose.Allowed (closeOS os) e.bind
  name : ShellClose.Allowed (closeOS os) e.name
  release : e.release.Valid (closeOS os)

def localByte (w : Input) (e : Replies) (i : Nat) :=
  ShellAddress.expectedByte w.address.family ⟨0,0⟩ (fun x => e.source x.toNat) i

inductive Request where
  | startup (request : Winsock.Request)
  | socket (domain kind protocol : Word)
  | ioctl (fd cmd value : Word)
  | fcntl (request : ShellFcntl.Request)
  | reset (request : Winsock.Request)
  | option (fd level key value : Word)
  | bind (fd : Word) (address : List UInt8)
  | name (fd : Word) (family : Family) (capacity : Nat)
  | close (fd : Word)
  | cleanup
  deriving DecidableEq

def socket (os : OS) (f : Family) : Request :=
  .socket (BitVec.ofNat 64 (nativeFamily os f)) (if os = .linux then 0x80802 else 2)
    (if os = .windows then 17 else 0)

def only (os : OS) (fd : Word) : Request :=
  .option fd 41 (if os = .linux then 26 else 27) 1

def buffer (os : OS) (fd : Word) (receive : Bool) : Request :=
  .option fd (if os = .linux then 1 else 65535)
    (if os = .linux then (if receive then 8 else 7)
     else (if receive then 0x1002 else 0x1001)) 4194304

def bind (os : OS) (fd : Word) (a : Peer) : Request :=
  .bind fd ((nativeAddress os a.family a.port a.ip).take (nativeLength a.family))

inductive Outcome where
  | full
  | startupFailed
  | socketFailed
  | retired (fd : Word)
  | bound (fd : Word)
  deriving DecidableEq

structure Attempt where
  calls : List Request
  outcome : Outcome

def Attempt.before (r : Request) (a : Attempt) : Attempt := ⟨r :: a.calls,a.outcome⟩

def cleanup (os : OS) : List Request := if os = .windows then [.cleanup] else []

def retire (os : OS) (fd : Word) : Attempt := ⟨.close fd :: cleanup os,.retired fd⟩

def attach (os : OS) (a : Peer) (e : Replies) (fd : Word) : Attempt :=
  Attempt.before (buffer os fd true) <| Attempt.before (buffer os fd false) <|
    Attempt.before (bind os fd a) <|
      if e.bind.setWidth 32 ≠ 0 then retire os fd
      else Attempt.before (.name fd a.family 32) <|
        if e.name.setWidth 32 ≠ 0 then retire os fd else ⟨[],.bound fd⟩

def options (os : OS) (a : Peer) (e : Replies) (fd : Word) : Attempt :=
  if a.family = .ipv6 then
    Attempt.before (only os fd) <|
      if e.only.setWidth 32 ≠ 0 then retire os fd else attach os a e fd
  else attach os a e fd

def configure (os : OS) (a : Peer) (e : Replies) (fd : Word) : Attempt :=
  match os with
  | .linux => options .linux a e fd
  | .macos =>
    Attempt.before (.fcntl ⟨fd,4,4⟩) <|
      if e.nonblock ≠ 0 then retire .macos fd
      else Attempt.before (.fcntl ⟨fd,2,1⟩) <|
        if e.cloexec ≠ 0 then retire .macos fd else options .macos a e fd
  | .windows =>
    Attempt.before (.ioctl fd 0x8004667e 1) <|
      if e.nonblock ≠ 0 then retire .windows fd
      else Attempt.before (.reset (Winsock.request .reset fd)) (options .windows a e fd)

def acquire (os : OS) (a : Peer) (e : Replies) : Attempt :=
  Attempt.before (socket os a.family) <|
    match e.socket with
    | none => ⟨cleanup os,.socketFailed⟩
    | some fd => configure os a e fd

def attempt (os : OS) (w : Input) (e : Replies) : Attempt :=
  if w.sockets.length ≥ 4 then ⟨[],.full⟩
  else if os = .windows then
    Attempt.before (.startup (Winsock.request .startup 0)) <|
      if e.startup ≠ 0 then ⟨[],.startupFailed⟩ else acquire os w.address e
  else acquire os w.address e

structure Report where
  handle : Word
  close : Word
  cleanup : Word
  started : Word
  deriving DecidableEq

def failure (os : OS) (e : Replies) (fd : Option Word) : Report :=
  let recd := ShellClose.record (closeOS os) (fd.getD (-1)) e.release
  ⟨recd.fd,if fd.isSome then recd.close else 0,
    (recd.cleanup.getD 0).zeroExtend 64,if os = .windows then 1 else 0⟩

inductive Publication where
  | unchanged
  | error (report : Report)
  | success (id : Nat) (address : Nat → BitVec 8)

structure Result where
  status : Word
  active : List Word
  output : Publication

def finish (os : OS) (w : Input) (e : Replies) : Outcome → Result
  | .full => ⟨1,w.sockets,.unchanged⟩
  | .startupFailed => ⟨0,w.sockets,.error ⟨-1,0,0,0⟩⟩
  | .socketFailed => ⟨0,w.sockets,.error (failure os e none)⟩
  | .retired fd => ⟨0,w.sockets,.error (failure os e (some fd))⟩
  | .bound fd => ⟨0,w.sockets ++ [fd],.success w.sockets.length (localByte w e)⟩

def result (os : OS) (w : Input) (e : Replies) :=
  finish os w e (attempt os w e).outcome

end Quic.ShellBind

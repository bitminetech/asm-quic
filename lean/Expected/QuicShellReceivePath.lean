import Expected.QuicShellUDPPath
import Reference.QuicShellReceive

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)
open Quic.ShellSockaddr (OS Family)
open Quic.ShellReceive (Attempt Request request Reply Replies Input Datagram)

/-- Provider arguments and the private child call are observable.
    The payload and the remote IP and port are absent from this trace. -/
inductive Query where
  | recvfrom (call off : Nat) (args : Request)
  | decode (off : Nat) (family : Family)

def Query.effect : Query → Option Request
  | .recvfrom _ _ args => some args
  | .decode .. => none

structure Turn where
  socket : Nat
  fd : Word
  off : Nat
  outcome : Option (Family × Nat)

def turn (a : Attempt) : Turn :=
  ⟨a.socket,a.fd,a.atByte,match a.reply with
    | .error => none
    | .received d => some (d.family,d.payload.length)⟩

def calls (os : OS) (i : Nat) (t : Turn) :=
  Query.recvfrom i t.off (request os t.fd) ::
    match t.outcome with
    | none => []
    | some (family,_) => [.decode t.off family]

def script (os : OS) : Nat → List Turn → List Query
  | _, [] => []
  | i, t :: rest => calls os i t ++ script os (i+1) rest

structure Reader where
  word : Address → Option Word
  byteAt : Address → BitVec 8

structure Inputs (os : OS) (mem : Reader) (p : Key) (w : Input) : Prop where
  valid : w.Valid os p.extent
  header : mem.word p.list = some (BitVec.ofNat 64 p.extent)
  offset : mem.word (p.list+8) = some (BitVec.ofNat 64 w.offset)
  used : mem.word (p.list+16) = some (BitVec.ofNat 64 w.used)
  count : mem.word (p.arg+8) = some (BitVec.ofNat 64 w.sockets.length)
  handles : ∀ i (hi : i < w.sockets.length),
    mem.word (plus p.arg (16+40*i)) = some w.sockets[i]

structure Published (mem : Reader) (ptr : Address) (socket : Nat) (d : Datagram) : Prop where
  size : mem.word ptr = some (BitVec.ofNat 64 d.size)
  kind : mem.word (ptr+8) = some 1
  id : mem.word (ptr+16) = some (BitVec.ofNat 64 socket)
  count : mem.word (ptr+56) = some (BitVec.ofNat 64 d.payload.length)
  peer : ∀ i : Fin 32, mem.byteAt (plus (ptr+24) i.val) = d.peer i.val
  payload : ∀ i (hi : i < d.payload.length), mem.byteAt (plus (ptr+64) i) = d.payload[i]

def Appended (mem : Reader) (p : Key) (xs : List Attempt) :=
  ∀ a ∈ xs, ∀ d, a.reply = .received d → Published mem (plus p.list a.atByte) a.socket d

inductive Action where
  | cpu (event : Event)
  | native (trap : Option Event) (port : Port) (request : Query)

def Action.safe (r : Routine) (a : Profile) (p : Key) : Action → Prop
  | .cpu e | .native (some e) _ _ => Safe r a p e
  | .native none _ _ => True

def Action.call : Action → Option Query
  | .cpu _ => none
  | .native _ _ q => some q

structure Engine (S : Type) where
  pc : S → Option Address
  step : S → Option (Move S)
  ready : S → Port → Query → Prop
  reply : S → Port → Query → S → Prop

variable {S : Type}

/-- Every interaction must be reachable with the actual arguments and
    permissions. All successors allowed by its ABI must reach the return. -/
inductive Executes (eng : Engine S) (ret : Address) :
    S → List Query → List Action → (S → Prop) → Prop where
  | done {s post} (back : eng.pc s = some ret) (out : post s) :
      Executes eng ret s [] [] post
  | step {s u e cs xs post} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.cpu e u))
      (tail : Executes eng ret u cs xs post) :
      Executes eng ret s cs (.cpu e :: xs) post
  | invoke {s ev port c cs xs post} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.native ev port))
      (grants : eng.ready s port c)
      (possible : ∃ t, eng.reply s port c t)
      (resume : ∀ t, eng.reply s port c t → Executes eng ret t cs xs post) :
      Executes eng ret s (c :: cs) (.native ev port c :: xs) post

/-- Runs may return early. Neither the arguments nor the final state
    are assumed. The environment supplies the next response at a gate. -/
inductive Run (eng : Engine S) (ret : Address) :
    S → List Query → List Action → S → Prop where
  | done {s cs} (back : eng.pc s = some ret) : Run eng ret s cs [] s
  | step {s u e cs xs t} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.cpu e u)) (tail : Run eng ret u cs xs t) :
      Run eng ret s cs (.cpu e :: xs) t
  | invoke {s u ev port c cs xs t} (localPC : eng.pc s ≠ some ret)
      (run : eng.step s = some (.native ev port))
      (reply : eng.reply s port c u)
      (tail : Run eng ret u cs xs t) :
      Run eng ret s (c :: cs) (.native ev port c :: xs) t

end Quic.ShellUDP.Receive

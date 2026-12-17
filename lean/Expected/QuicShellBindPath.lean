import Expected.QuicShellBindImage
import Expected.QuicShellBindResources
import Expected.QuicHeapFreeContract

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.HeapFree.Registered (Event Access inside)
open Quic.Put24.Contract (Profile)

def frameSize (r : Routine) (a : Profile) := (image r a).frame
def Key.frame (p : Key) (r : Routine) (a : Profile) := p.sp - BitVec.ofNat 64 (frameSize r a)
def Key.body (p : Key) (r : Routine) (a : Profile) : Region := ⟨p.entry,(image r a).code.length⟩
def Key.buffer (p : Key) (_r : Routine) : Region := ⟨p.arg,176⟩
def Key.part (p : Key) : Region := ⟨p.list,40⟩
def Key.request (p : Key) : Region := ⟨p.input,32⟩
def Key.saved (p : Key) (a : Profile) : Region := ⟨p.sp,a.stack⟩
def Key.stack (p : Key) (r : Routine) (a : Profile) : Region :=
  ⟨p.frame r a - BitVec.ofNat 64 (p.reserve + a.stack),p.reserve + a.stack + frameSize r a⟩
def Stub.text (t : Stub) (p : Key) : Region := ⟨t.thunk+p.slide,t.code.length⟩
def Stub.cell (t : Stub) (p : Key) : Region := ⟨t.slot+p.slide,8⟩

def Key.localCode (p : Key) (r : Routine) (a : Profile) (v : Address) :=
  (p.body r a).Contains v ∨ ∃ t ∈ (image r a).imports, (t.text p).Contains v
def Key.loader (p : Key) (r : Routine) (a : Profile) (v : Address) :=
  ∃ t ∈ (image r a).imports, (t.cell p).Contains v
def Key.nativeArea (p : Key) (r : Routine) (a : Profile) (v : Address) :=
  (p.stack r a).Contains v ∨ (platform a = .macos ∧ p.loader r a v)
def Key.changed (p : Key) (r : Routine) (a : Profile) (v : Address) :=
  p.nativeArea r a v ∨ p.part.Contains v ∨ (p.buffer r).Contains v

structure Geometry (r : Routine) (a : Profile) (p : Key) : Prop where
  low : frameSize r a + a.stack + p.reserve ≤ p.sp.toNat
  high : (p.saved a).Valid
  align : p.sp.toNat % 16 = a.stack
  code : (p.body r a).Valid
  imports : ∀ t ∈ (image r a).imports, (t.text p).Valid ∧ (t.cell p).Valid ∧
    (p.body r a).Disjoint (t.text p)
  buffer : (p.buffer r).Valid
  aligned : p.arg.toNat % 8 = 0
  part : p.part.Valid
  listAlign : p.list.toNat % 8 = 0
  request : p.request.Valid
  requestAlign : p.input.toNat % 8 = 0
  requestApart : ∀ v, p.request.Contains v → ¬ p.changed r a v ∧
    ¬ p.localCode r a v ∧ ¬ (p.saved a).Contains v ∧ ¬ p.loader r a v
  listApart : ∀ v, p.part.Contains v → ¬ p.nativeArea r a v ∧
    ¬ p.localCode r a v ∧ ¬ (p.saved a).Contains v ∧ ¬ (p.buffer r).Contains v
  returns : ¬ p.localCode r a p.ret
  protectedCode : ∀ v, p.localCode r a v →
    ¬ (p.stack r a).Contains v ∧ ¬ (p.buffer r).Contains v ∧ ¬ p.loader r a v
  protectedSlot : ∀ v, p.loader r a v → ¬ (p.stack r a).Contains v ∧ ¬ (p.buffer r).Contains v
  protectedReturn : ∀ v, (p.saved a).Contains v →
    ¬ (p.stack r a).Contains v ∧ ¬ (p.buffer r).Contains v ∧ ¬ p.loader r a v
  apart : (p.buffer r).Disjoint (p.stack r a)
  dispatch : ∀ v, p.localCode r a v → gate a p v = none
  gatesBound : ∀ v port, (v,port) ∈ gates a p → gate a p v = some port ∧ v ≠ p.ret
  listSlots : ∀ v, p.part.Contains v → ¬ p.loader r a v

def Safe (r : Routine) (a : Profile) (p : Key) (ev : Event) :=
  (inside (p.body r a) ev.pc ev.width ∨
    ∃ t ∈ (image r a).imports, inside (t.text p) ev.pc ev.width) ∧
  ∀ op ∈ ev.data, match op with
    | (.read,v,n) => inside (p.stack r a) v n ∨ inside (p.saved a) v n ∨
        inside (p.buffer r) v n ∨ inside p.part v n ∨ inside p.request v n ∨
        ∃ t ∈ (image r a).imports, inside (t.cell p) v n
    | (.write,v,n) => inside (p.stack r a) v n ∨ inside p.part v n ∨ inside (p.buffer r) v n


open Quic.ShellBind (Input Request Replies Attempt Allowed attempt)
open Quic.ShellSend (Peer)
open Quic.ShellSockaddr (OS Family)

inductive Query where
  | provider (args : Request)
  | encode (address : Peer)
  | decode (family : Family) (slot : Option Nat)

def Query.effect : Query → Option Request
  | .provider r => some r
  | _ => none

def expand (a : Peer) (r : Request) : List Query :=
  match r with
  | .bind .. => [.encode a,.provider r]
  | _ => [.provider r]

def script (w : Input) (x : Attempt) : List Query :=
  x.calls.flatMap (expand w.address) ++
    match x.outcome with
    | .bound _ => [.decode w.address.family (some w.sockets.length),.decode w.address.family none]
    | _ => []

structure Reader where
  word : Address → Option Word
  byteAt : Address → BitVec 8

structure Inputs (os : OS) (mem : Reader) (p : Key) (w : Input) : Prop where
  valid : w.Valid os
  count : mem.word (p.arg+8) = some (BitVec.ofNat 64 w.sockets.length)
  handles : ∀ i (hi : i < w.sockets.length),
    mem.word (plus p.arg (16+40*i)) = some w.sockets[i]
  family : mem.word p.input = some (BitVec.ofNat 64 w.address.family.portableCode)
  port : mem.word (p.input+8) = some (w.address.port.zeroExtend 64)
  portBytes : ShellSockaddr.portAt mem.byteAt p.input = w.address.port
  address : ShellSockaddr.ipAt mem.byteAt p.input = w.address.ip

inductive Action where
  | cpu (event : Event)
  | native (trap : Option Event) (port : Port) (request : Query)

def Action.safe (r : Routine) (a : Profile) (p : Key) : Action → Prop
  | .cpu e | .native (some e) _ _ => Safe r a p e
  | .native none _ _ => True

def Action.call : Action → Option Query
  | .cpu _ => none
  | .native _ _ q => some q

inductive Move (S : Type) where
  | cpu (event : Event) (state : S)
  | native (trap : Option Event) (port : Port)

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

end Quic.ShellUDP.Bind

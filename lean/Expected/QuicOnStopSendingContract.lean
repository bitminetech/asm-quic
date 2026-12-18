import Expected.QuicStreamDropModel
import Expected.QuicOnStopSendingLinked
import Expected.QuicPeerStreamMachine
import Reference.QuicOnStopSending

namespace Quic.OnStopSending.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)

structure Calls (p : Profile) where
  peer : Load p
  drop : Load p
  release : Load p
  receive : StreamDrop.Registered.Links p
  inner : PeerStream.Registered.Calls p

structure Resolved {p : Profile} (l : Load p) (c : Calls p) : Prop where
  peer : Child l c.peer (linkMap p).peerEntry (linkMap p).peer
  drop : Child l c.drop (StreamDrop.Registered.linkMap p).entry (linkMap p).drop
  release : StreamDrop.Registered.releaseLoad c.drop c.release
  inner : PeerStream.Registered.Resolved c.peer c.inner

inductive Callee where
  | peer
  | drop
  deriving DecidableEq

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  dropEntry : Address
  heapEntry : Address
  peer : PeerStream.Registered.Buffers
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 112
  | _ => 24

def writable (p : Profile) := frame p + p.stack + PeerStream.Registered.writable p

namespace Buffers
variable (b : Buffers) (p : Profile)

abbrev state := b.peer.state
abbrev request := b.peer.request
abbrev output := b.peer.output
abbrev extent := b.peer.extent

def input : Region := ⟨b.request,24⟩
def arena : Region := ⟨b.state,b.extent⟩
def answer : Region := ⟨b.output,16⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def child : Callee → Address
  | .peer => b.peer.entry
  | .drop => b.dropEntry

def resume := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 36
  | .linuxRV => 34
  | _ => 19)

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def dropResume := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 104
  | .linuxRV => 106
  | _ => 86)

def drop : StreamDrop.Registered.Buffers :=
  ⟨b.dropEntry,b.heapEntry,b.state,b.output + 8,b.childSP p,b.dropResume p,b.extent⟩

def receiver := StreamDrop.Registered.receiveBuffers p (b.drop p)

def images : List Region :=
  b.code p :: (b.drop p).code p :: (b.receiver p).code p ::
    (b.drop p).callee p :: b.peer.images p

end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  requestAlign : b.request.toNat % 8 = 0
  outputAlign : b.output.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  peerStack : b.peer.sp = b.childSP p
  valid : ∀ r ∈ b.input :: b.arena :: b.answer :: b.stack p :: b.images p, r.Valid
  apart : (b.input :: b.arena :: b.answer :: b.stack p :: b.images p).Pairwise Region.Disjoint
  returns : ∀ r ∈ b.input :: b.arena :: b.answer :: b.stack p :: b.images p, ¬ r.Contains b.ret

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.input a n ∨ inside b.arena a n ∨ inside (b.stack p) a n ∨ inside b.answer a n
  | (.write, a, n) => inside b.answer a n ∨ inside b.arena a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.answer.Contains v ∧ ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.OnStopSending.Registered

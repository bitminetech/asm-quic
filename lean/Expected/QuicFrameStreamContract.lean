import Expected.QuicOnStreamFrameMachine
import Expected.QuicFrameStreamLinked
import Reference.QuicFrameStream

namespace Quic.FrameStream.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)

structure Calls (p : Profile) where
  receiver : Load p
  inner : OnStreamFrame.Registered.Calls p

structure Resolved {p : Profile} (l : Load p) (c : Calls p) : Prop where
  receiver : Child l c.receiver (linkMap p).receiverEntry (linkMap p).receiver
  inner : OnStreamFrame.Registered.Resolved c.receiver c.inner

inductive Callee where
  | receiver
  deriving DecidableEq

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  request : Address
  packet : Address
  capacity : Nat
  inner : OnStreamFrame.Registered.Buffers
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 112
  | .linuxRV => 128
  | _ => 120

def writable (p : Profile) := frame p + p.stack + OnStreamFrame.Registered.writable p

namespace Buffers
variable (b : Buffers) (p : Profile)

abbrev state := b.inner.state
abbrev output := b.inner.output
abbrev extent := b.inner.extent

def input : Region := ⟨b.request,32⟩
def source : Region := ⟨b.packet,b.capacity⟩
def arena : Region := ⟨b.state,b.extent⟩
def answer : Region := ⟨b.output,16⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def child : Callee → Address
  | .receiver => b.inner.entry

def resume := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 228
  | .linuxRV => 190
  | _ => 231)

def code : Region := ⟨b.entry, (fetchImage p).length⟩

def args := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 64
  | .linuxRV => 80
  | _ => 32)

def receiver (h : Header) : OnStreamFrame.Registered.Buffers :=
  { b.inner with data := b.packet + BitVec.ofNat 64 h.base, dataSize := h.skip + h.count }

def images : List Region := b.code p :: b.inner.images p

end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  dataAlign : b.packet.toNat % 8 = 0
  source : b.source.Valid
  separated : ∀ r ∈ b.arena :: b.answer :: b.stack p :: b.images p, b.source.Disjoint r
  outside : ¬ b.source.Contains b.ret
  requestAlign : b.request.toNat % 8 = 0
  outputAlign : b.output.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  receiverStack : b.inner.sp = b.childSP p
  receiverArgs : b.inner.request = b.args p
  receiverReturn : b.inner.ret = b.resume p
  peerStack : b.inner.peer.sp = b.inner.childSP p
  valid : ∀ r ∈ b.input :: b.arena :: b.answer :: b.stack p :: b.images p, r.Valid
  apart : (b.input :: b.arena :: b.answer :: b.stack p :: b.images p).Pairwise Region.Disjoint
  returns : ∀ r ∈ b.input :: b.arena :: b.answer :: b.stack p :: b.images p, ¬ r.Contains b.ret

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.input a n ∨ inside b.source a n ∨ inside b.arena a n ∨ inside (b.stack p) a n ∨ inside b.answer a n
  | (.write, a, n) => inside b.answer a n ∨ inside b.arena a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.answer.Contains v ∧ ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.FrameStream.Registered

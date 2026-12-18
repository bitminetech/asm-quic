import Expected.QuicSegmentAddMachine
import Expected.QuicRxLimitsBaseline
import Expected.QuicOnStreamFrameLinked
import Expected.QuicPeerStreamMachine
import Reference.QuicOnStreamFrame

namespace Quic.OnStreamFrame.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)

structure Calls (p : Profile) where
  peer : Load p
  segment : Load p
  alloc : Load p
  limits : Load p
  inner : PeerStream.Registered.Calls p

structure Resolved {p : Profile} (l : Load p) (c : Calls p) : Prop where
  peer : Child l c.peer (linkMap p).peerEntry (linkMap p).peer
  limits : Child l c.limits (RxLimits.linkedEntry p) (linkMap p).limits
  segment : Child l c.segment (SegmentAdd.Registered.linkMap p).entry (linkMap p).segment
  alloc : Child c.segment c.alloc (SegmentAdd.Registered.linkMap p).allocEntry
    (SegmentAdd.Registered.linkMap p).alloc
  inner : PeerStream.Registered.Resolved c.peer c.inner

inductive Callee where
  | peer
  | limits
  | segment
  deriving DecidableEq

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  limitsEntry : Address
  segmentEntry : Address
  heapEntry : Address
  data : Address
  dataSize : Nat
  peer : PeerStream.Registered.Buffers
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 128
  | .linuxRV => 144
  | _ => 88

def writable (p : Profile) := frame p + p.stack + PeerStream.Registered.writable p

namespace Buffers
variable (b : Buffers) (p : Profile)

abbrev state := b.peer.state
abbrev request := b.peer.request
abbrev output := b.peer.output
abbrev extent := b.peer.extent

def input : Region := ⟨b.request,48⟩
def source : Region := ⟨b.data,b.dataSize⟩
def arena : Region := ⟨b.state,b.extent⟩
def answer : Region := ⟨b.output,16⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def child : Callee → Address
  | .peer => b.peer.entry
  | .limits => b.limitsEntry
  | .segment => b.segmentEntry

def resume := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 72
  | .linuxRV => 66
  | _ => 63)

def limitsResume := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 128
  | .linuxRV => 116
  | _ => 131)

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def segmentResume := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 196
  | .linuxRV => 168
  | _ => 204)

def args := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 96
  | .linuxRV => 112
  | _ => 0)

def limitArgs := b.args p + BitVec.ofNat 64 p.stack * 2

def segment : SegmentAdd.Registered.Buffers :=
  ⟨b.segmentEntry,b.heapEntry,b.state,b.args p,b.data,b.output,b.childSP p,
    b.segmentResume p,b.extent,b.dataSize⟩

def limitsCode : Region := ⟨b.limitsEntry, RxLimits.imageExtent p⟩

def images : List Region :=
  b.code p :: (b.segment p).code p :: b.limitsCode p ::
    (b.segment p).allocCode p :: b.peer.images p

end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  dataAlign : b.data.toNat % 8 = 0
  source : b.source.Valid
  separated : ∀ r ∈ b.arena :: b.answer :: b.stack p :: b.images p, b.source.Disjoint r
  outside : ¬ b.source.Contains b.ret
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

end Quic.OnStreamFrame.Registered

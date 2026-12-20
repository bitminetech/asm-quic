import Expected.QuicStreamOutLinked
import Expected.QuicStreamFreeContract
import Reference.QuicStreamOut
import Expected.QuicStreamFrameContract

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  arena : Address
  request : Address
  packet : Address
  output : Address
  report : Address
  connOffset : Nat
  table : Nat
  streamOffset : Nat
  q : Source
  flags : UInt64
  losses : Losses
  gate : MayElicit.Input
  child : Callee → Address

/-- Bytes below the incoming SP. Only x86 has a caller return slot. -/
def frame : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 192
  | .linuxRV => 192
  | _ => 168

/-- The deepest child is the STREAM writer with its own admission and ring calls. -/
def depth (p : Profile) := p.stack + StreamFrame.Registered.writable p
def writable (p : Profile) := frame p + depth p

def used (p : Profile) (k : Callee) := k ∈ (linkMap p).nested.map Child.kind

namespace Buffers
variable (b : Buffers) (p : Profile)

def code : Region := ⟨b.entry,(fetchImage p).length⟩
def state : Region := ⟨b.arena,b.q.arena⟩
def stream := b.arena + BitVec.ofNat 64 b.streamOffset
def slot : Region := ⟨b.stream,352⟩
def args : Region := ⟨b.request,40⟩
def record : Region := ⟨b.packet,160⟩
def wire : Region := ⟨b.output,b.q.skip + b.q.room⟩
def counts : Region := ⟨b.report,8⟩
def connection := b.arena + BitVec.ofNat 64 b.connOffset
def cursor := b.output + BitVec.ofNat 64 b.q.skip
def fp := b.sp - BitVec.ofNat 64 (frame p)
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,writable p + p.stack⟩
def locals : Region := ⟨b.fp p,frame p⟩

def changed : List Region :=
  [⟨b.stream + 48,8⟩,⟨b.stream + 104,8⟩,⟨b.stream + 128,1⟩,
   ⟨b.stream + 136,64⟩,⟨b.connection + 2120,8⟩]

def inputs : List Region := [b.args]
def exclusive : List Region := [b.state,b.record,b.wire,b.counts,b.stack p]
def regions : List Region := b.exclusive p ++ b.code p :: b.inputs
end Buffers

/-- The state owns the stream and connection. Their addresses are derived
    from checked offsets in the caller's arena. -/
structure Geometry (p : Profile) (b : Buffers) : Prop where
  skip : b.q.skip < 8
  conn : b.connOffset + 2520 ≤ b.table
  connStart : 1480 ≤ b.connOffset
  position : b.streamOffset = b.table + b.q.slot.toNat * 352
  streamEnd : b.streamOffset + 352 ≤ b.q.arena
  layout : ∃ l : StreamIndex.Layout (BitVec.ofNat 64 b.table) (BitVec.ofNat 64 b.streamOffset),
    l.stream.stateBase = b.arena ∧ l.stream.stateSize = b.q.arena ∧
    l.index.toNat = b.q.slot.toNat ∧ ∃ i < l.stream.connectionCount, b.connOffset = 1480 + 2520*i
  sent : b.q.sent.toNat ≤ b.q.queue.written
  offset : b.q.queue.written < 2^62
  slots : b.gate.referenceCount.toNat ≤ AddRef.capacity
  count : b.losses.count ≤ 4
  ranges : ∀ i, i < b.losses.count →
    b.q.queue.base ≤ (b.losses.slot i).first ∧ (b.losses.slot i).first < (b.losses.slot i).stop ∧
      (b.losses.slot i).stop ≤ b.q.sent.toNat
  ordered : ∀ i j, i < j → j < b.losses.count → (b.losses.slot i).stop ≤ (b.losses.slot j).first
  connAlign : b.connOffset % 8 = 0
  aligned : ∀ v ∈ [b.arena,b.stream,b.request,b.packet,b.output,b.report], v.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.regions p, r.Valid
  apart : (b.exclusive p).Pairwise Region.Disjoint
  separateReads : ∀ r ∈ b.exclusive p, ∀ s ∈ b.code p :: b.inputs, r.Disjoint s
  returns : ¬ (b.code p).Contains b.ret
  childReturns : ∀ k, used p k → b.child k ≠ b.ret
  childEntry : ∀ k, used p k → ¬ (b.code p).Contains (b.child k)
  distinct : ∀ i j, used p i → used p j → b.child i = b.child j → i = j

def reads (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.state a n ∨ inside b.args a n ∨
    inside b.record a n ∨ inside (b.stack p) a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  (∃ r ∈ b.changed, inside r a n) ∨
  inside b.record a n ∨ inside b.wire a n ∨ inside b.counts a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  (∀ r ∈ b.changed, ¬ r.Contains v) ∧
  ¬ b.record.Contains v ∧ ¬ b.wire.Contains v ∧ ¬ b.counts.Contains v ∧ ¬ (b.scratch p).Contains v

abbrev Site (p : Profile) := Fin (linkMap p).nested.length
abbrev Calls (p : Profile) := Site p → Load p

def callSite {p : Profile} (i : Site p) := (linkMap p).nested.get i

def Resolved {p : Profile} (l : Load p) (calls : Calls p) : Prop :=
  ∀ i, StreamFree.Registered.Child l (calls i) (callSite i).entry (callSite i).edge

def continuation {p : Profile} (l : Load p) := l.actualCall + BitVec.ofNat 64 p.callLength

structure Located {p : Profile} (l : Load p) (calls : Calls p) (b : Buffers) : Prop where
  entry : b.entry = l.actualEntry
  returning : b.ret = continuation l
  child : ∀ i, b.child (callSite i).kind = (calls i).actualEntry

end Quic.StreamOut.Registered

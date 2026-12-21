import Expected.QuicPacketBuildLinked
import Expected.QuicStreamFreeContract
import Reference.QuicPacketBuild
import Expected.QuicFramesOutContract

namespace Quic.PacketBuild.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.AppFrames.Registered (Slot head WellFormed)

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  arena : Address
  request : Address
  packet : Address
  output : Address
  destinationSize : Nat
  client : Bool
  keyPhase : UInt64
  tokenOffset : Nat
  tokenSize : Nat
  number : UInt64
  connOffset : Nat
  table : Nat
  slots : List Slot
  q : AppFrames.Request
  start : Nat
  space : Nat
  phase : UInt64
  now : Nat
  received : Nat
  ranges : List AckFrame.Interval
  handshakeKeys : UInt64
  appKeys : UInt64
  error : UInt64
  cryptoOffset : Nat
  cryptoSize : Nat
  cryptoSent : UInt64
  ackCount : UInt64
  ackAt : UInt64
  errorBound : error.toNat < 2^62
  cryptoBound : cryptoSize < 2^48
  flags : UInt64
  pending : Bool
  sent : Nat
  gate : MayElicit.Input
  child : Callee → Address

/-- Bytes below the incoming SP. Only x86 has a caller return slot. -/
def frame : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 176
  | .linuxRV => 192
  | _ => 168

/-- Include the full stack below the frame writer's return address. -/
def depth (p : Profile) := p.stack + FramesOut.Registered.writable p
def writable (p : Profile) := frame p + depth p

def used (p : Profile) (k : Callee) := k ∈ (linkMap p).nested.map Child.kind

namespace Buffers
variable (b : Buffers) (p : Profile)

def code : Region := ⟨b.entry,(fetchImage p).length⟩
def state : Region := ⟨b.arena,b.q.arena⟩
def streamOffset (i : UInt32) := b.table + i.toNat * 352
def stream (i : UInt32) := b.arena + BitVec.ofNat 64 (b.streamOffset i)
def slot (i : UInt32) : Region := ⟨b.stream i,352⟩
def args : Region := ⟨b.request,24⟩
def record : Region := ⟨b.packet,160⟩
def wire : Region := ⟨b.output,1184⟩
def datagram : Region := ⟨b.output,1200⟩
def token := b.arena + BitVec.ofNat 64 b.tokenOffset
def retry : Region := ⟨b.token,b.tokenSize⟩
def connection := b.arena + BitVec.ofNat 64 b.connOffset
def spaceOffset := b.connOffset + 344 + 496*b.space
def sprec := b.connection + BitVec.ofNat 64 (344 + 496*b.space)
def source := b.arena + BitVec.ofNat 64 b.cryptoOffset
def payload : Region := ⟨b.source,b.cryptoSize⟩
def cursor := b.output + BitVec.ofNat 64 b.start
def fp := b.sp - BitVec.ofNat 64 (frame p)
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,writable p + p.stack⟩
def locals : Region := ⟨b.fp p,frame p⟩

def fields (i : UInt32) : List Region :=
  [⟨b.stream i + 48,8⟩,⟨b.stream i + 104,8⟩,⟨b.stream i + 128,1⟩,⟨b.stream i + 136,64⟩]

def changed : List Region :=
  [⟨b.connection + 72,8⟩,⟨b.connection + 224,8⟩,⟨b.connection + 2120,8⟩,
    ⟨b.sprec,8⟩,⟨b.sprec + 40,8⟩,⟨b.sprec + 48,8⟩,⟨b.sprec + 384,8⟩] ++
    b.slots.flatMap (fun s => match s with
      | .unassigned _ => []
      | .assigned q _ _ => b.fields q.slot)

def changes : List Region := ⟨b.sprec + 8,8⟩ :: b.changed

def inputs : List Region := [b.args]
def exclusive : List Region := [b.state,b.record,b.datagram,b.stack p]
def regions : List Region := b.exclusive p ++ b.code p :: b.inputs
end Buffers

/-- All extents are supplied independently of the arena contents. -/
structure Geometry (p : Profile) (b : Buffers) : Prop where
  start : b.start ≤ 1104
  cid : b.destinationSize ≤ 20
  keyPhase : b.keyPhase.toNat ≤ 1
  number : b.number.toNat < 2^62
  token : b.tokenSize ≠ 0 → b.table ≤ b.tokenOffset ∧ b.tokenOffset + b.tokenSize ≤ b.q.arena
  emptyFlags : b.gate.packetFlags = 0
  emptyRefs : b.gate.referenceCount = 0
  tag : b.output.toNat + 1200 ≤ 2^64
  space : b.space ≤ 2
  crypto : b.cryptoSent.toNat ≤ b.cryptoSize
  extent : b.cryptoSize ≠ 0 → b.table ≤ b.cryptoOffset ∧ b.cryptoOffset + b.cryptoSize ≤ b.q.arena
  now : b.now < 2^64
  received : b.received < 2^64
  ranges : ∀ r rs, b.ranges = r :: rs → AckFrame.Valid ⟨b.start,b.now,b.space,b.received,r,rs⟩
  conn : b.connOffset + 2520 ≤ b.table
  connStart : 1480 ≤ b.connOffset
  table : ∃ n, 0 < n ∧ n < 65536 ∧ b.table = StreamAt.tableOffset n ∧
    b.table ≤ b.q.arena ∧ ∃ i < n, b.connOffset = 1480 + 2520*i
  unique : (b.slots.map Slot.index).Nodup
  layout : ∀ x ∈ b.slots,
    ∃ l : StreamAt.Layout (BitVec.ofNat 64 b.table) (BitVec.ofNat 64 x.index.toNat),
      l.stateBase = b.arena ∧ l.stateSize = b.q.arena
  streams : ∀ q f ls, Slot.assigned q f ls ∈ b.slots → WellFormed q ls
  connAlign : b.connOffset % 8 = 0
  aligned : ∀ v ∈ [b.arena,b.request,b.packet,b.output], v.toNat % 8 = 0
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
  (∃ r ∈ b.changes, inside r a n) ∨
  inside b.record a n ∨ inside b.wire a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  (∀ r ∈ b.changes, ¬ r.Contains v) ∧
  ¬ b.record.Contains v ∧ ¬ b.wire.Contains v ∧ ¬ (b.scratch p).Contains v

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

end Quic.PacketBuild.Registered

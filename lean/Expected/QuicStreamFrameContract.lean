import Expected.QuicStreamFrameLinked
import Expected.QuicStreamFreeContract
import Reference.QuicStreamFrame

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  arena : Address
  stream : Address
  request : Address
  packet : Address
  output : Address
  report : Address
  connOffset : Nat
  q : Request
  child : Callee → Address

/-- Bytes below the incoming SP. Only x86 has a caller return slot. -/
def frame : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 224
  | .linuxRV => 240
  | _ => 184

/-- The admission gate, including its ring check, borrows 64 bytes
    below its own entry SP. The remaining children are leaves. -/
def depth (p : Profile) := p.stack + 64
def writable (p : Profile) := frame p + depth p

def used (p : Profile) (k : Callee) := k ∈ (linkMap p).nested.map Child.kind

namespace Buffers
variable (b : Buffers) (p : Profile)

def code : Region := ⟨b.entry,(fetchImage p).length⟩
def state : Region := ⟨b.arena,b.q.arena⟩
def slot : Region := ⟨b.stream,352⟩
def args : Region := ⟨b.request,64⟩
def record : Region := ⟨b.packet,160⟩
def wire : Region := ⟨b.output,b.q.start + b.q.room⟩
def counts : Region := ⟨b.report,16⟩
def connection := b.arena + BitVec.ofNat 64 b.connOffset
def cursor := b.output + BitVec.ofNat 64 b.q.start
def fp := b.sp - BitVec.ofNat 64 (frame p)
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,writable p + p.stack⟩
def locals : Region := ⟨b.fp p,frame p⟩

def inputs : List Region := [b.state,b.slot,b.args]
def exclusive : List Region := [b.record,b.wire,b.counts,b.stack p]
def regions : List Region := b.exclusive p ++ b.code p :: b.inputs
end Buffers

/-- The stream and the connection may be borrowed from the arena. No
    separation between read-only arguments is required. -/
structure Geometry (p : Profile) (b : Buffers) : Prop where
  skip : b.q.start < 8
  conn : b.connOffset + 2240 ≤ b.q.arena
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
  inside b.state a n ∨ inside b.slot a n ∨ inside b.args a n ∨
    inside b.record a n ∨ inside (b.stack p) a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.record a n ∨ inside b.wire a n ∨ inside b.counts a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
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

end Quic.StreamFrame.Registered

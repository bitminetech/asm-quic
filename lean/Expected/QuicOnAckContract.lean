import Expected.QuicStreamFreeContract
import Expected.QuicOnAckLinked
import Expected.QuicDetectLossLayout

namespace Quic.OnAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  arena : Address
  request : Address
  ranges : Address
  rangeExtent : Nat
  extent : Nat
  conn : Nat
  child : Callee → Address

def frame : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 176
  | .linuxRV => 192
  | _ => 168

def depth (p : Profile) := p.stack + DetectLoss.Registered.totalSize p
def writable (p : Profile) := frame p + depth p

def used (p : Profile) (k : Callee) := k ∈ (linkMap p).nested.map Child.kind

namespace Buffers
variable (b : Buffers) (p : Profile)

def code : Region := ⟨b.entry,(fetchImage p).length⟩
def state : Region := ⟨b.arena,b.extent⟩
def args : Region := ⟨b.request,32⟩
def pairs : Region := ⟨b.ranges,b.rangeExtent⟩
def clock := b.arena + 208
def connection := b.arena + BitVec.ofNat 64 b.conn
def fp := b.sp - BitVec.ofNat 64 (frame p)
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,writable p + p.stack⟩
def locals : Region := ⟨b.fp p,frame p⟩

def exclusive : List Region := [b.state,b.stack p]
def regions : List Region := b.exclusive p ++ [b.code p,b.args,b.pairs]
end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  extent : b.extent < 2^64
  conn : b.conn + 2520 ≤ b.extent
  fixed : 928 ≤ b.conn
  connAlign : b.conn % 8 = 0
  aligned : ∀ v ∈ [b.arena,b.request,b.ranges], v.toNat % 8 = 0
  inputs : b.args.Disjoint b.pairs
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.regions p, r.Valid
  apart : (b.exclusive p).Pairwise Region.Disjoint
  separateReads : ∀ r ∈ b.exclusive p, ∀ s ∈ [b.code p,b.args,b.pairs], r.Disjoint s
  returns : ∀ r ∈ b.regions p, ¬ r.Contains b.ret
  childReturns : ∀ k, used p k → b.child k ≠ b.ret
  childEntry : ∀ k, used p k → ¬ (b.code p).Contains (b.child k)
  distinct : ∀ i j, used p i → used p j → b.child i = b.child j → i = j

def reads (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.state a n ∨ inside b.args a n ∨ inside b.pairs a n ∨ inside (b.stack p) a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.state a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.state.Contains v ∧ ¬ (b.scratch p).Contains v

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

end Quic.OnAck.Registered

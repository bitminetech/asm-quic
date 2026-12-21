import Expected.QuicConnTellLinked
import Expected.QuicStreamTellContract
import Expected.QuicConnTellPublic
import Requirements.QuicStreamCredit

namespace Quic.ConnTell.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Layout where
  connections : Nat
  streams : Nat
  owner : Nat

def Layout.table (l : Layout) := StreamAt.tableOffset l.connections
def Layout.conn (l : Layout) := ConnAt.slotOffset ConnAt.tableOffset l.owner
def Layout.slot (l : Layout) (i : Nat) := StreamAt.slotOffset l.table i
def Layout.focus (l : Layout) (prior : List Nat) (i : Nat) (later : List Nat) : StreamFree.Layout :=
  ⟨l.connections,l.streams,l.owner,i,prior,later⟩

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  arena : Address
  request : Address
  actions : Address
  reserve : Address
  extent : Nat
  capacity : Nat
  layout : Layout
  child : Callee → Address

def frame : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 160
  | .linuxRV => 176
  | _ => 152

def depth (p : Profile) := p.stack + StreamTell.Registered.writable p
def writable (p : Profile) := frame p + depth p

def used (p : Profile) (k : Callee) := k ∈ (linkMap p).nested.map Child.kind

namespace Buffers
variable (b : Buffers) (p : Profile)

def code : Region := ⟨b.entry,(fetchImage p).length⟩
def state : Region := ⟨b.arena,b.extent⟩
def args : Region := ⟨b.request,8⟩
def list : Region := ⟨b.actions,b.capacity⟩
def reserveWord : Region := ⟨b.reserve,8⟩
def connection := b.arena + BitVec.ofNat 64 b.layout.conn
def fp := b.sp - BitVec.ofNat 64 (frame p)
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,writable p + p.stack⟩
def locals : Region := ⟨b.fp p,frame p⟩

def exclusive : List Region := [b.state,b.list,b.stack p]
def regions : List Region := b.exclusive p ++ [b.code p,b.args,b.reserveWord]
end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  header : 24 ≤ b.capacity
  size : b.capacity < 2^64
  extent : b.extent < 2^64
  conn : b.layout.conn + 2520 ≤ b.layout.table
  fixed : 1480 ≤ b.layout.conn
  tableEnd : b.layout.table + b.layout.streams * 352 ≤ b.extent
  connAlign : b.layout.conn % 8 = 0
  aligned : ∀ v ∈ [b.arena,b.request,b.actions,b.reserve], v.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.regions p, r.Valid
  apart : (b.exclusive p).Pairwise Region.Disjoint
  separateReads : ∀ r ∈ b.exclusive p, ∀ s ∈ [b.code p,b.args,b.reserveWord], r.Disjoint s
  returns : ∀ r ∈ b.regions p, ¬ r.Contains b.ret
  childReturns : ∀ k, used p k → b.child k ≠ b.ret
  childEntry : ∀ k, used p k → ¬ (b.code p).Contains (b.child k)
  distinct : ∀ i j, used p i → used p j → b.child i = b.child j → i = j

def reads (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.state a n ∨ inside b.args a n ∨ inside b.reserveWord a n ∨ inside b.list a n ∨ inside (b.stack p) a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.state a n ∨ inside b.list a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.state.Contains v ∧ ¬ b.list.Contains v ∧ ¬ (b.scratch p).Contains v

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

end Quic.ConnTell.Registered

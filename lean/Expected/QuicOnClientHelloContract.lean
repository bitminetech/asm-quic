import Expected.QuicOnClientHelloLinked
import Expected.QuicTPReadContract
import Expected.QuicStreamFreeContract

namespace Quic.OnClientHello.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open TPRead.Registered (extent)

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  connection : Address
  stateBase : Address
  tls : Address
  work : Address
  start : Address
  stop : Address
  child : Callee → Address

/-- Private frame below the incoming SP. On x86 the nested CALL writes
    one additional word and the incoming return word is read-only. -/
def frame : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 160
  | .linuxRV => 176
  | _ => 152

/-- The reader is the deepest child. A nested x86 CALL puts its return
    address immediately below the local frame. -/
def depth (p : Profile) := p.stack + TPRead.Registered.writable p
def writable (p : Profile) := frame p + depth p

def used (p : Profile) (k : Callee) := k ∈ (linkMap p).nested.map Child.kind

namespace Buffers
variable (b : Buffers) (p : Profile)

def code : Region := ⟨b.entry,(fetchImage p).length⟩
def input : Region := ⟨b.start,b.stop.toNat - b.start.toNat⟩
def record : Region := ⟨b.connection,extent⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,writable p + p.stack⟩
def locals : Region := ⟨b.fp p,frame p⟩
def stage := b.work + 8024
def staging : Region := ⟨b.stage,4096⟩
def session : Region := ⟨b.tls,8176⟩
def regions : List Region := [b.record,b.input,b.stack p,b.code p,b.staging,b.session]
end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  ordered : b.start.toNat ≤ b.stop.toNat
  capacity : b.input.size ≤ 4080
  stateStart : b.stateBase.toNat ≤ b.start.toNat
  stateConnection : b.stateBase.toNat ≤ b.connection.toNat
  stateTLS : b.stateBase.toNat ≤ b.tls.toNat
  tlsAlign : b.tls.toNat % 8 = 0
  connectionAlign : b.connection.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  workAlign : b.work.toNat % 8 = 0
  workBound : b.work.toNat + 12120 ≤ 2^64
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.regions p, r.Valid
  apart : (b.regions p).Pairwise Region.Disjoint
  returns : ¬ (b.code p).Contains b.ret
  childReturns : ∀ k, used p k → b.child k ≠ b.ret
  childEntry : ∀ k, used p k → ¬ (b.code p).Contains (b.child k)
  distinct : ∀ i j, used p i → used p j → b.child i = b.child j → i = j

def reads (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.record a n ∨ inside b.input a n ∨ inside (b.stack p) a n ∨ inside b.staging a n ∨
    inside b.session a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.record a n ∨ inside (b.scratch p) a n ∨ inside b.staging a n ∨
    inside b.session a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.record.Contains v ∧ ¬ (b.scratch p).Contains v ∧ ¬ b.staging.Contains v ∧ ¬ b.session.Contains v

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

end Quic.OnClientHello.Registered

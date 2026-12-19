import Expected.QuicOnLossTimerLinked
import Expected.QuicDetectLossLayout

namespace Quic.OnLossTimer.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Buffers where
  entry : Address
  state : Address
  request : Address
  sp : Address
  ret : Address
  extent : Nat
  conn : Nat
  child : Callee → Address

def frame : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 128
  | .linuxRV => 144
  | _ => 120

/-- The loss detector is the deepest of the six direct callees.
    Include the CALL word below the local frame on x86-64. -/
def borrowed (p : Profile) := p.stack + DetectLoss.Registered.totalSize p
def writable (p : Profile) := frame p + borrowed p

namespace Buffers
variable (b : Buffers) (p : Profile)

def code : Region := ⟨b.entry,(fetchImage p).length⟩
def input : Region := ⟨b.request,8⟩
def arena : Region := ⟨b.state,b.extent⟩
def connection := b.state + BitVec.ofNat 64 b.conn
def clock := b.state + 208
def fp := b.sp - BitVec.ofNat 64 (frame p)
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,writable p + p.stack⟩
def locals : Region := ⟨b.fp p,frame p⟩
def childSP := b.fp p - BitVec.ofNat 64 p.stack
def work := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 96
  | .linuxRV => 112
  | _ => 32)
def regions : List Region := [b.input,b.arena,b.stack p,b.code p]
end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  stateAlign : b.state.toNat % 8 = 0
  requestAlign : b.request.toNat % 8 = 0
  connAlign : b.conn % 8 = 0
  slot : b.conn + 2520 ≤ b.extent
  afterHeader : 928 ≤ b.conn
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.regions p, r.Valid
  apart : (b.regions p).Pairwise Region.Disjoint
  returns : ¬ (b.code p).Contains b.ret
  childReturns : ∀ k, b.child k ≠ b.ret
  childEntry : ∀ k, ¬ (b.code p).Contains (b.child k)
  distinct : ∀ i j, b.child i = b.child j → i = j

def reads (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.input a n ∨ inside b.arena a n ∨ inside (b.stack p) a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.arena a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.OnLossTimer.Registered

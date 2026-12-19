import Expected.QuicAckFrameLinked

namespace Quic.AckFrame.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Buffers where
  entry : Address
  state : Address
  request : Address
  sp : Address
  ret : Address
  space : Address
  answer : Address
  child : Callee → Address

def frame : Profile → Nat
  | .linuxArm | .macosArm | .windowsArm => 144
  | .linuxRV => 160
  | _ => 88

def writable (p : Profile) := frame p + p.stack

namespace Buffers
variable (b : Buffers) (p : Profile)

def code : Region := ⟨b.entry,(fetchImage p).length⟩
def input : Region := ⟨b.request,24⟩
def arena : Region := ⟨b.state,1184⟩
def record : Region := ⟨b.space,496⟩
def output : Region := ⟨b.answer,8⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p,writable p⟩
def stack : Region := ⟨b.stackBase p,writable p + p.stack⟩
def locals : Region := ⟨b.fp p,frame p⟩
def childSP := b.fp p - BitVec.ofNat 64 p.stack
def work := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .macosArm | .windowsArm => 0
  | .linuxRV => 112
  | _ => 16)
def regions : List Region := [b.output,b.arena,b.stack p,b.code p,b.input,b.record]
end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  stateAlign : b.state.toNat % 8 = 0
  requestAlign : b.request.toNat % 8 = 0
  spaceAlign : b.space.toNat % 8 = 0
  answerAlign : b.answer.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.regions p, r.Valid
  apart : [b.output,b.arena,b.stack p,b.code p].Pairwise Region.Disjoint
  borrowed : ∀ r ∈ [b.input,b.record], ∀ w ∈ [b.output,b.arena,b.stack p,b.code p], r.Disjoint w
  returns : ¬ (b.code p).Contains b.ret
  childReturns : ∀ k, b.child k ≠ b.ret
  childEntry : ∀ k, ¬ (b.code p).Contains (b.child k)
  distinct : ∀ i j, b.child i = b.child j → i = j

def reads (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.record a n ∨ inside b.input a n ∨ inside b.arena a n ∨ inside (b.stack p) a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.output a n ∨ inside b.arena a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.output.Contains v ∧ ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.AckFrame.Registered

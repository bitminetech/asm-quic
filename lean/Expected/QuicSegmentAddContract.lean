import Expected.QuicSegmentAddLinked
import Expected.QuicStreamFreeContract
import Expected.QuicHeapAllocLinked
import Expected.QuicSegmentAddPublic

namespace Quic.SegmentAdd.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)

structure Calls (p : Profile) where
  alloc : Load p

inductive Callee where
  | alloc
  deriving DecidableEq

structure Buffers where
  entry : Address
  alloc : Address
  state : Address
  args : Address
  data : Address
  outcome : Address
  sp : Address
  ret : Address
  extent : Nat
  dataSize : Nat
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 112
  | .linuxRV => 128
  | _ => 104

def allocatorSize : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 226
  | _ => 232

def writable (p : Profile) := frame p + p.stack

namespace Buffers
variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.args,32⟩
def source : Region := ⟨b.data,b.dataSize⟩
def result : Region := ⟨b.outcome,8⟩
def arena : Region := ⟨b.state, b.extent⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def request := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 112
  | _ => 32)
def output := b.request p + 8

def child : Callee → Address
  | .alloc => b.alloc

def allocBuffers : HeapAlloc.Registered.Buffers :=
  ⟨b.alloc, b.state, b.request p, b.output p, b.childSP p,
    b.entry + BitVec.ofNat 64 (match p with
    | .linuxArm | .windowsArm | .macosArm => 176
    | .linuxRV => 136
    | _ => 167), b.extent⟩

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def allocCode : Region := ⟨b.alloc, allocatorSize p⟩
def images : List Region := [b.code p,b.allocCode p]
def regions : List Region := b.arena :: b.result :: b.stack p :: b.images p

end Buffers

structure Resolved {p : Profile} (l : Load p) (c : Calls p) (_b : Buffers) : Prop where
  alloc : Child l c.alloc (linkMap p).allocEntry (linkMap p).alloc

structure Geometry (p : Profile) (b : Buffers) : Prop where
  argsAlign : b.args.toNat % 8 = 0
  dataAlign : b.data.toNat % 8 = 0
  resultAlign : b.outcome.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.input :: b.source :: b.regions p, r.Valid
  apart : (b.regions p).Pairwise Region.Disjoint
  args : ∀ r ∈ b.regions p, b.input.Disjoint r
  data : ∀ r ∈ b.regions p, b.source.Disjoint r
  returns : ∀ r ∈ b.input :: b.source :: b.regions p, ¬ r.Contains b.ret

def reads (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.input a n ∨ inside b.source a n ∨ inside b.arena a n ∨ inside (b.stack p) a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.result a n ∨ inside b.arena a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.result.Contains v ∧ ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.SegmentAdd.Registered

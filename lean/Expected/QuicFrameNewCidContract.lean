import Expected.QuicFrameNewCidLinked
import Reference.QuicFrameNewCid

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

structure Buffers where
  entry : Address
  sp : Address
  ret : Address
  state : Address
  extent : Nat
  conn : Nat
  request : Address
  packet : Address
  output : Address
  first : Nat
  stop : Nat
  deriving DecidableEq

def writable (p : Profile) :=
  match p with
  | .linuxArm | .windowsArm | .macosArm => 112
  | .linuxRV => 128
  | _ => 120

namespace Buffers
variable (b : Buffers) (p : Profile)

def arena : Region := ⟨b.state,b.extent⟩
def input : Region := ⟨b.request,32⟩
def args : Request := ⟨b.conn,b.first,b.stop,24⟩
def source : Region := ⟨b.packet,b.stop⟩
def answer : Region := ⟨b.output,16⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def code : Region := ⟨b.entry, (fetchImage p).length⟩
def body (m : Bytes) :=
  (List.range (b.stop - b.first)).map fun i => m (b.packet.toNat + (b.first+i))

end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  dataAlign : b.packet.toNat % 8 = 0
  requestAlign : b.request.toNat % 8 = 0
  outputAlign : b.output.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  connAlign : b.conn % 8 = 0
  slot : b.conn + 2520 ≤ b.extent
  arena : b.arena.Valid
  order : b.first ≤ b.stop
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  source : b.source.Valid
  input : b.input.Valid
  answer : b.answer.Valid
  stack : (b.stack p).Valid
  code : (b.code p).Valid
  stateSep : ∀ r ∈ [b.input,b.source,b.answer,b.stack p,b.code p], b.arena.Disjoint r
  outputSep : ∀ r ∈ [b.input, b.source, b.stack p, b.code p], b.answer.Disjoint r
  stackSep : ∀ r ∈ [b.input, b.source, b.code p], (b.stack p).Disjoint r
  returns : ¬ (b.code p).Contains b.ret

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.arena a n ∨ inside b.input a n ∨ inside b.source a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.arena a n ∨ inside b.answer a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.arena.Contains v ∧ ¬ b.answer.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.FrameNewCid.Registered

import Expected.QuicCryptoOutLinked
import Expected.QuicCryptoOutLayout
import Expected.QuicStreamFreeContract
import Expected.QuicHeapAllocLinked
import Expected.QuicTlsAppendAligned

namespace Quic.CryptoOut.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)

structure Calls (p : Profile) where
  alloc : Load p
  append : Load p

inductive Callee where
  | alloc | append
  deriving DecidableEq

structure Buffers where
  entry : Address
  alloc : Address
  append : Address
  state : Address
  msg : Address
  args : Address
  sp : Address
  ret : Address
  extent : Nat
  msgSize : Nat
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 112
  | .linuxRV => 128
  | _ => 72

def callOffset (p : Profile) (k : Callee) : Nat :=
  match p, k with
  | .linuxRV, .alloc => 88
  | .linuxRV, .append => 138
  | .linuxX86, .alloc | .windowsX86, .alloc | .macosX86, .alloc => 99
  | .linuxX86, .append | .windowsX86, .append | .macosX86, .append => 174
  | _, .alloc => 104
  | _, .append => 172

def allocatorSize : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 226
  | _ => 232

def writable (p : Profile) := frame p + p.stack

namespace Buffers
variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.args, 24⟩
def source : Region := ⟨b.msg, b.msgSize⟩
def arena : Region := ⟨b.state, b.extent⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack

def allocRequest := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 112
  | _ => 16)
def descriptor := b.fp p + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 96
  | .linuxRV => 112
  | _ => 0)

def resume (k : Callee) := b.entry + BitVec.ofNat 64 (callOffset p k + p.callLength)

def allocBuffers : HeapAlloc.Registered.Buffers :=
  ⟨b.alloc, b.state, b.allocRequest p, b.allocRequest p + 8, b.childSP p,
    b.resume p .alloc, b.extent⟩

def appendKey (q : Request) (used : Nat) : TlsAppend.Public :=
  { entry := b.append, resume := b.resume p .append
    state := b.state + BitVec.ofNat 64 q.transcript, src := b.msg
    length := b.descriptor p, sp := b.childSP p, extent := b.msgSize
    used := used, count := q.count, sourceBase := some b.msg, sourceOffset := 0 }

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def allocCode : Region := ⟨b.alloc, allocatorSize p⟩
def appendCode : Region := ⟨b.append, TlsAppend.prefixSize p + TlsAppend.imageLength p⟩
def images : List Region := [b.code p,b.allocCode p,b.appendCode p]
def regions : List Region := b.arena :: b.stack p :: b.images p

end Buffers

structure Resolved {p : Profile} (l : Load p) (c : Calls p) : Prop where
  alloc : Child l c.alloc (linkMap p).allocEntry (linkMap p).alloc
  append : Child l c.append (linkMap p).appendEntry (linkMap p).append

structure Located {p : Profile} (l : Load p) (c : Calls p) (b : Buffers) : Prop where
  entry : b.entry = l.actualEntry
  alloc : b.alloc = c.alloc.actualEntry
  append : b.append = c.append.actualEntry
  returning : b.ret = continuation l

structure Geometry (p : Profile) (b : Buffers) : Prop where
  argsAlign : b.args.toNat % 8 = 0
  msgAlign : b.msg.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.input :: b.source :: b.regions p, r.Valid
  apart : (b.regions p).Pairwise Region.Disjoint
  args : ∀ r ∈ b.regions p, b.input.Disjoint r
  msg : ∀ r ∈ b.regions p, b.source.Disjoint r
  returns : ∀ r ∈ b.input :: b.source :: b.regions p, ¬ r.Contains b.ret

def Executable (p : Profile) (b : Buffers) (v : Address) :=
  ∃ r ∈ b.images p, r.Contains v

def reads (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.input a n ∨ inside b.source a n ∨ inside b.arena a n ∨ inside (b.stack p) a n

def writes (p : Profile) (b : Buffers) (a : Address) (n : Nat) : Prop :=
  inside b.arena a n ∨ inside (b.scratch p) a n

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => reads p b a n
  | (.write, a, n) => writes p b a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.CryptoOut.Registered

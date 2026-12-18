import Expected.QuicPeerStreamLinked
import Expected.QuicStreamFindContract
import Expected.QuicStreamNewContract

namespace Quic.PeerStream.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamFree.Registered (Child)

structure Calls (p : Profile) where
  lookup : Load p
  create : Load p
  inner : StreamNew.Registered.Calls p

structure Resolved {p : Profile} (l : Load p) (c : Calls p) : Prop where
  lookup : Child l c.lookup (linkMap p).lookupEntry (linkMap p).lookup
  create : Child l c.create (linkMap p).createEntry (linkMap p).create
  inner : StreamNew.Registered.Resolved c.create c.inner

inductive Callee where
  | lookup | create
  deriving DecidableEq

structure Buffers where
  entry : Address
  lookup : Address
  create : Address
  alloc : Address
  conn : Address
  index : Address
  state : Address
  request : Address
  output : Address
  sp : Address
  ret : Address
  extent : Nat
  deriving DecidableEq

def frame : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 128
  | .linuxRV => 144
  | _ => 88

def writable (p : Profile) := frame p + p.stack + StreamNew.Registered.stackWritable p

namespace Buffers
variable (b : Buffers) (p : Profile)

def input : Region := ⟨b.request,16⟩
def arena : Region := ⟨b.state,b.extent⟩
def answer : Region := ⟨b.output,16⟩
def stackBase := b.sp - BitVec.ofNat 64 (writable p)
def scratch : Region := ⟨b.stackBase p, writable p⟩
def stack : Region := ⟨b.stackBase p, writable p + p.stack⟩
def fp := b.sp - BitVec.ofNat 64 (frame p)
def childSP := b.fp p - BitVec.ofNat 64 p.stack
def localBase := b.fp p + BitVec.ofNat 64 (frame p - (if p.stack = 8 then 88 else 32))
def lookupOut := b.localBase p + 8

def child : Callee → Address
  | .lookup => b.lookup
  | .create => b.create

def lookupRet := b.entry + BitVec.ofNat 64 (if p.stack = 8 then 63 else 72)
def createRet := b.entry + BitVec.ofNat 64 (match p with
  | .linuxArm | .windowsArm | .macosArm => 184
  | .linuxRV => 152
  | _ => 170)

def inner : StreamNew.Registered.Buffers :=
  ⟨b.create,b.alloc,b.conn,b.index,b.state,b.localBase p,b.childSP p,b.createRet p,b.extent⟩

def code : Region := ⟨b.entry, (fetchImage p).length⟩
def lookupCode : Region := ⟨b.lookup, (StreamFind.fetchImage p).length⟩
def images : List Region :=
  b.code p :: b.lookupCode p :: (b.inner p).images p

end Buffers

structure Geometry (p : Profile) (b : Buffers) : Prop where
  requestAlign : b.request.toNat % 8 = 0
  outputAlign : b.output.toNat % 8 = 0
  stateAlign : b.state.toNat % 8 = 0
  stackAlign : b.sp.toNat % 16 = p.stack
  below : writable p ≤ b.sp.toNat
  valid : ∀ r ∈ b.input :: b.arena :: b.answer :: b.stack p :: b.images p, r.Valid
  apart : (b.input :: b.arena :: b.answer :: b.stack p :: b.images p).Pairwise Region.Disjoint
  returns : ∀ r ∈ b.input :: b.arena :: b.answer :: b.stack p :: b.images p, ¬ r.Contains b.ret

def permitted (p : Profile) (b : Buffers) (e : Event) : Prop :=
  inside (b.code p) e.pc e.width ∧
  ∀ op ∈ e.data, match op with
  | (.read, a, n) => inside b.input a n ∨ inside b.arena a n ∨ inside (b.stack p) a n
  | (.write, a, n) => inside b.answer a n ∨ inside b.arena a n ∨ inside (b.scratch p) a n

def untouched (p : Profile) (b : Buffers) (v : Address) : Prop :=
  ¬ b.answer.Contains v ∧ ¬ b.arena.Contains v ∧ ¬ (b.scratch p).Contains v

end Quic.PeerStream.Registered

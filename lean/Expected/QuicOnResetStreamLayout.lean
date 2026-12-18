import Expected.QuicOnResetStreamExecution

namespace Quic.OnResetStream.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)

structure Located {p : Profile} (l : Load p) (c : Calls p) (b : Buffers) : Prop where
  entry : b.entry = l.actualEntry
  peer : PeerStream.Registered.Located c.peer c.inner b.peer
  drop : b.dropEntry = c.drop.actualEntry
  heap : b.heapEntry = c.release.actualEntry
  limits : b.limitsEntry = c.limits.actualEntry
  resume : b.peer.ret = b.resume p
  returning : b.ret = continuation l

def Readable (p : Profile) (b : Buffers) (v : Address) :=
  b.input.Contains v ∨ b.arena.Contains v ∨ (b.stack p).Contains v ∨ b.answer.Contains v

def Writable (p : Profile) (b : Buffers) (v : Address) :=
  b.answer.Contains v ∨ b.arena.Contains v ∨ (b.scratch p).Contains v

def Executable (p : Profile) (b : Buffers) (v : Address) :=
  ∃ r ∈ b.images p, r.Contains v

def Immutable (p : Profile) (b : Buffers) (read prior : Address → BitVec 8) :=
  ∀ v, Executable p b v → read v = prior v

def callerBinding {p : Profile} (l : Load p) (b : Buffers)
    (read : Address → BitVec 8) (exec : Address → Nat → Prop) : Prop :=
  l.linkedEntry = (linkMap p).entry ∧
  ∃ edge ∈ (linkMap p).incoming,
    let text := edge.setup ++ edge.call ++ edge.resume
    let base := l.actualCall - BitVec.ofNat 64 edge.setup.length
    let r : Region := ⟨base, text.length⟩
    l.linkedCall = edge.site ∧ edge.setup.length ≤ l.actualCall.toNat ∧ r.Valid ∧
    b.arena.Disjoint r ∧ b.answer.Disjoint r ∧ (b.stack p).Disjoint r ∧
    exec base text.length ∧ readsImage read base text

def view (mem : Bytes) (base : Address) : Bytes := fun j => mem (base.toNat + j)

open EthLib.Networking.Quic (Varint)

structure Resources (b : Buffers) (m : Bytes) where
  peer : PeerStream.Registered.Resources b.peer m
  errorCode : Varint
  size : Varint
  value : HeapAlloc.readLE m (b.request.toNat + 16) 8 = errorCode.val
  finalSize : HeapAlloc.readLE m (b.request.toNat + 24) 8 = size.val
  declared : HeapAlloc.readLE m (b.request.toNat + 32) 8 = 1

def resolved {b : Buffers} {m : Bytes} (r : Resources b m) :=
  PeerStream.Registered.expected r.peer

end Quic.OnResetStream.Registered

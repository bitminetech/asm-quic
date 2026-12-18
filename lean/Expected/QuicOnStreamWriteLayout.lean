import Expected.QuicOnStreamWriteExecution

namespace Quic.OnStreamWrite.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)

structure Located {p : Profile} (l : Load p) (c : Calls p) (b : Buffers) : Prop where
  entry : b.entry = l.actualEntry
  lookup : b.lookup = c.lookup.actualEntry
  slot : b.slot = c.slot.actualEntry
  alloc : b.alloc = c.alloc.actualEntry
  copy : b.copy = c.copy.actualEntry
  reset : b.reset = c.reset.actualEntry
  drop : b.drop = c.drop.actualEntry
  release : b.release = c.release.actualEntry
  returning : b.ret = continuation l

def Readable (p : Profile) (b : Buffers) (v : Address) :=
  b.input.Contains v ∨ b.arena.Contains v ∨ (b.stack p).Contains v

def Writable (p : Profile) (b : Buffers) (v : Address) :=
  b.arena.Contains v ∨ (b.scratch p).Contains v

def Executable (p : Profile) (b : Buffers) (v : Address) :=
  ∃ r ∈ b.images p, r.Contains v

def Immutable (p : Profile) (b : Buffers) (read prior : Address → BitVec 8) :=
  ∀ v, Executable p b v → read v = prior v

def lookupSite (p : Profile) : StreamLost.Linked.Incoming :=
  ((Lookup.Linked.sites p .stream).filter fun e =>
    BitVec.ofNat 64 e.pc == (linkMap p).lookup.site).headD ⟨0, [], [], []⟩

def lookupLoaded (p : Profile) (b : Buffers) (read : Address → BitVec 8) :=
  let e := lookupSite p
  Lookup.Holds read ((b.lookupBuffers p).incoming p e).base e.window ∧
  Lookup.Holds read b.lookup (Lookup.Linked.text p .stream) ∧
  Lookup.Holds read b.slot (Slot.Registered.image p)

def callerBinding {p : Profile} (l : Load p) (b : Buffers)
    (read : Address → BitVec 8) (exec : Address → Nat → Prop) : Prop :=
  l.linkedEntry = (linkMap p).entry ∧
  ∃ edge ∈ (linkMap p).incoming,
    let text := edge.setup ++ edge.call ++ edge.resume
    let base := l.actualCall - BitVec.ofNat 64 edge.setup.length
    let r : Region := ⟨base, text.length⟩
    l.linkedCall = edge.site ∧ edge.setup.length ≤ l.actualCall.toNat ∧ r.Valid ∧
    b.arena.Disjoint r ∧ (b.stack p).Disjoint r ∧
    exec base text.length ∧ readsImage read base text

def view (mem : Bytes) (base : Address) : Bytes := fun j => mem (base.toNat + j)

end Quic.OnStreamWrite.Registered

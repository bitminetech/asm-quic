import Expected.QuicFrameNewCidExecution

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)

structure Located {p : Profile} (l : Load p) (b : Buffers) : Prop where
  entry : b.entry = l.actualEntry
  returning : b.ret = continuation l

def Readable (p : Profile) (b : Buffers) (v : Address) :=
  b.arena.Contains v ∨ b.input.Contains v ∨ (b.stack p).Contains v ∨ b.source.Contains v

def Writable (p : Profile) (b : Buffers) (v : Address) :=
  b.arena.Contains v ∨ b.answer.Contains v ∨ (b.scratch p).Contains v

def Executable (p : Profile) (b : Buffers) (v : Address) :=
  (b.code p).Contains v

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


structure Resources (b : Buffers) (m : Bytes) : Prop where
  connection : HeapAlloc.readLE m b.request.toNat 8 = b.conn
  first : HeapAlloc.readLE m (b.request.toNat + 8) 8 = b.first
  stop : HeapAlloc.readLE m (b.request.toNat + 16) 8 = b.stop
  kind : HeapAlloc.readLE m (b.request.toNat + 24) 8 = 24

end Quic.FrameNewCid.Registered

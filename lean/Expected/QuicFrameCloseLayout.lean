import Expected.QuicFrameCloseExecution

namespace Quic.FrameClose.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)

structure Located {p : Profile} (l : Load p) (c : Calls p) (b : Buffers) : Prop where
  entry : b.entry = l.actualEntry
  decoder : b.decoder = c.decoder.actualEntry
  drain : b.drain = c.drain.base
  timer : b.timer = c.drain.timer
  period : b.period = c.drain.pto
  resume : b.drainRet p = c.drain.returnPC
  returning : b.ret = continuation l

def Readable (p : Profile) (b : Buffers) (v : Address) :=
  b.wire.Contains v ∨ b.clock.Contains v ∨ b.input.Contains v ∨ b.arena.Contains v ∨ (b.stack p).Contains v

def Writable (p : Profile) (b : Buffers) (v : Address) :=
  b.arena.Contains v ∨ (b.scratch p).Contains v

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
    b.arena.Disjoint r ∧ (b.stack p).Disjoint r ∧
    exec base text.length ∧ readsImage read base text

def view (mem : Bytes) (base : Address) : Bytes := fun j => mem (base.toNat + j)

end Quic.FrameClose.Registered

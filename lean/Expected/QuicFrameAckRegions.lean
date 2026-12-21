import Expected.QuicFrameAckExecution
import Expected.QuicTPReadRegions

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)

open Quic.TPRead.Registered (readsImage)

def Executable (p : Profile) (b : Buffers) (v : Address) := (b.code p).Contains v

def Readable (p : Profile) (b : Buffers) (v : Address) :=
  b.state.Contains v ∨ b.args.Contains v ∨ b.input.Contains v ∨ b.workspace.Contains v ∨
    (b.stack p).Contains v

def Writable (p : Profile) (b : Buffers) (v : Address) :=
  b.state.Contains v ∨ b.workspace.Contains v ∨ b.output.Contains v ∨ (b.scratch p).Contains v

def Immutable (p : Profile) (b : Buffers) (read prior : Address → BitVec 8) :=
  ∀ v, Executable p b v → read v = prior v

def callerBinding {p : Profile} (l : Load p) (b : Buffers)
    (read : Address → BitVec 8) (exec : Address → Nat → Prop) : Prop :=
  l.linkedEntry = (linkMap p).entry ∧
  (∃ edge ∈ (linkMap p).incoming,
    let text := edge.setup ++ edge.call ++ edge.resume
    let base := l.actualCall - BitVec.ofNat 64 edge.setup.length
    let r : Region := ⟨base, text.length⟩
    l.linkedCall = edge.site ∧ edge.setup.length ≤ l.actualCall.toNat ∧ r.Valid ∧
    b.state.Disjoint r ∧ b.args.Disjoint r ∧ (b.stack p).Disjoint r ∧ b.input.Disjoint r ∧
    b.workspace.Disjoint r ∧ b.output.Disjoint r ∧
    exec base text.length ∧ readsImage read base text)

end Quic.FrameAck.Registered

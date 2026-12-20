import Expected.QuicOnClientHelloExecution
import Expected.QuicTPReadRegions

namespace Quic.OnClientHello.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)

open Quic.TPRead (Wire)
open Quic.TPRead.Registered (octets readsImage)

def Executable (p : Profile) (b : Buffers) (v : Address) := (b.code p).Contains v

def Readable (p : Profile) (b : Buffers) (v : Address) :=
  b.record.Contains v ∨ b.input.Contains v ∨ (b.stack p).Contains v ∨ b.staging.Contains v ∨ b.session.Contains v

def Writable (p : Profile) (b : Buffers) (v : Address) :=
  b.record.Contains v ∨ (b.scratch p).Contains v ∨ b.staging.Contains v ∨ b.session.Contains v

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
    b.record.Disjoint r ∧ (b.stack p).Disjoint r ∧ b.staging.Disjoint r ∧ b.session.Disjoint r ∧
    exec base text.length ∧ readsImage read base text)

def view (mem : Bytes) (base : Address) : Bytes := fun j => mem (base.toNat + j)

def incomingWire (b : Buffers) (mem : Bytes) := octets mem b.start.toNat b.input.size

end Quic.OnClientHello.Registered

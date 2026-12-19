import Expected.QuicAckFrameExecution
import Expected.QuicStreamFreeContract

namespace Quic.AckFrame.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Load Profile)

abbrev Calls (p : Profile) := Fin 6 → Load p

def callSite (p : Profile) (i : Fin 6) : Child :=
  (linkMap p).nested[i.val]'(by
    have h : (linkMap p).nested.length = 6 := by cases p <;> rfl
    rw [h]
    exact i.isLt)

def Resolved {p : Profile} (l : Load p) (calls : Calls p) : Prop :=
  ∀ i, StreamFree.Registered.Child l (calls i) (callSite p i).entry (callSite p i).edge

structure Located {p : Profile} (l : Load p) (calls : Calls p) (b : Buffers) : Prop where
  entry : b.entry = l.actualEntry
  returning : b.ret = continuation l
  child : ∀ i, b.child (callSite p i).kind = (calls i).actualEntry

def Executable (p : Profile) (b : Buffers) (v : Address) := (b.code p).Contains v

def Readable (p : Profile) (b : Buffers) (v : Address) :=
  b.record.Contains v ∨ b.input.Contains v ∨ b.arena.Contains v ∨ (b.stack p).Contains v

def Writable (p : Profile) (b : Buffers) (v : Address) :=
  b.output.Contains v ∨ b.arena.Contains v ∨ (b.scratch p).Contains v

def Immutable (p : Profile) (b : Buffers) (read prior : Address → BitVec 8) :=
  ∀ v, Executable p b v → read v = prior v

def callerBinding {p : Profile} (l : Load p) (b : Buffers)
    (read : Address → BitVec 8) (exec : Address → Nat → Prop) : Prop :=
  l.linkedEntry = (linkMap p).entry ∧
  (let edge := (linkMap p).incoming
    let text := edge.setup ++ edge.call ++ edge.resume
    let base := l.actualCall - BitVec.ofNat 64 edge.setup.length
    let r : Region := ⟨base, text.length⟩
    l.linkedCall = edge.site ∧ edge.setup.length ≤ l.actualCall.toNat ∧ r.Valid ∧
    b.output.Disjoint r ∧ b.arena.Disjoint r ∧ (b.stack p).Disjoint r ∧
    exec base text.length ∧ readsImage read base text)

def view (mem : Bytes) (base : Address) : Bytes := fun j => mem (base.toNat + j)

end Quic.AckFrame.Registered

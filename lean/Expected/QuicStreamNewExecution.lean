import Expected.QuicStreamNewContract
import Expected.QuicAllocSlotContract

namespace Quic.StreamNew.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapFree.Registered (Event)

def allocation (e : Quic.AllocSlot.Registered.Event) : Event :=
  ⟨e.pc, e.width, match e.data with
    | some (.read, a, n) => [(.read, a, n)]
    | some (.write, a, n) => [(.write, a, n)]
    | none => []⟩

inductive Part where
  | wrapper | alloc | conn | index
  deriving DecidableEq

def Part.region (profile : Profile) (p : Buffers) : Part → Region
  | .wrapper => p.code profile
  | .alloc => p.alloc profile
  | .conn => p.conn profile
  | .index => p.index profile

/-- The instruction relation uses the linked function containing the PC.
    The unchecked execution does not require a callee precondition or any
    data access condition. The checked execution records a separate proof
    of each call's entry requirements at the point of execution. -/
structure Engine (S : Type) where
  pc : S → Option Address
  instruction : Part → Address → S → Event → S → Prop

variable {S : Type}

inductive Path (cpu : Engine S) (profile : Profile) (p : Buffers)
    (check : Part → S → Prop) : List Event → S → S → Prop where
  | nil (s) : Path cpu profile p check [] s s
  | cons {s u t : S} {part : Part} {e : Event} {es : List Event}
      (current : cpu.pc s = some e.pc)
      (selected : (part.region profile p).Contains e.pc)
      (fetched : cpu.instruction part (part.region profile p).base s e u)
      (safe : check part s)
      (tail : Path cpu profile p check es u t) :
      Path cpu profile p check (e :: es) s t

def Deterministic (cpu : Engine S) : Prop :=
  ∀ part base s e u e' u', cpu.instruction part base s e u →
    cpu.instruction part base s e' u' → e = e' ∧ u = u'

def Runs (cpu : Engine S) (profile : Profile) (p : Buffers)
    (s : S) (es : List Event) (t : S) : Prop :=
  Path cpu profile p (fun _ _ => True) es s t ∧ cpu.pc t = some p.ret

end Quic.StreamNew.Registered

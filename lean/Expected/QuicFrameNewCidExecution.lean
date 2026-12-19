import Expected.QuicFrameNewCidContract

namespace Quic.FrameNewCid.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

structure Engine (S : Type) where
  pc : S → Option Address
  instruction : Address → S → Event → S → Prop

variable {S : Type} (cpu : Engine S) (p : Profile) (b : Buffers)

inductive Path : List Event → S → S → Prop where
  | nil (s) : Path [] s s
  | cons {s u t : S} {e : Event} {es : List Event}
      (current : cpu.pc s = some e.pc)
      (selected : (b.code p).Contains e.pc)
      (fetched : cpu.instruction b.entry s e u)
      (tail : Path es u t) : Path (e :: es) s t

def Deterministic : Prop :=
  ∀ base s e u e' u', cpu.instruction base s e u → cpu.instruction base s e' u' →
    e = e' ∧ u = u'

/-- No call grants, memory postconditions or resource checks appear in
    the transition relation or in the first-return stopping rule. -/
inductive Next : S → S → Prop where
  | one {s t : S} {e : Event}
      (current : cpu.pc s = some e.pc)
      (selected : (b.code p).Contains e.pc)
      (fetched : cpu.instruction b.entry s e t) : Next s t

inductive First : S → S → Prop where
  | done {s} (ret : cpu.pc s = some b.ret) : First s s
  | more {s u t} (before : cpu.pc s ≠ some b.ret) (step : Next cpu p b s u)
      (tail : First u t) : First s t

end Quic.FrameNewCid.Registered

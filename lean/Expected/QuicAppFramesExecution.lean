import Expected.QuicAppFramesContract

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

/-- One instruction in the application frame writer. Child runs use their own
    registered execution relations, starting with the live CPU state. -/
structure Engine (S : Type) where
  pc : S → Option Address
  instruction : Address → S → Event → S → Prop

inductive Observation (α : Type) where
  | step (e : Event)
  | nested (k : Callee) (log : α)

structure Children (S : Type) where
  Log : Type
  run : Callee → S → S → Prop
  witness : Callee → S → S → Log → Prop

def cost {α : Type} (count : α → Nat) (xs : List (Observation α)) :=
  (xs.map fun x => match x with
    | .step _ => 1
    | .nested _ log => count log).sum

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

variable (c : Children S)

/-- No call grants, memory postconditions or resource checks appear in
    the transition relation or in the first-return stopping rule. -/
inductive Next : S → S → Prop where
  | one {s t : S} {e : Event}
      (current : cpu.pc s = some e.pc)
      (selected : (b.code p).Contains e.pc)
      (fetched : cpu.instruction b.entry s e t) : Next s t
  | child {s t : S} (k : Callee) (present : used p k) (atEntry : cpu.pc s = some (b.child k))
      (run : c.run k s t) : Next s t

inductive First : S → S → Prop where
  | done {s} (ret : cpu.pc s = some b.ret) : First s s
  | more {s u t} (before : cpu.pc s ≠ some b.ret) (step : Next cpu p b c s u)
      (tail : First u t) : First s t

/-- A certificate covers each individual application writer instruction and each
    invocation on the path, including the concrete nested trace. -/
inductive Route : List (Observation c.Log) → S → S → Prop where
  | block {s t es} (path : Path cpu p b es s t)
      (scope : ∀ e ∈ es, permitted p b e) : Route (es.map Observation.step) s t
  | call {s t e} (k : Callee) (present : used p k) (atEntry : cpu.pc s = some (b.child k))
      (run : c.run k s t) (grants : c.witness k s t e)
      (unique : ∀ u, c.run k s u → t = u) : Route [.nested k e] s t
  | append {s t u xs ys} (a : Route xs s t) (d : Route ys t u) : Route (xs ++ ys) s u

end Quic.AppFrames.Registered

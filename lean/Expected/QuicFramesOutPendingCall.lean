import Expected.QuicFramesOutExecution
import Expected.QuicFramesOutData
import Expected.QuicAppPendingBaseline

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)

open Quic.Expected.AppPending.Baseline (imageExtent)

/-- The selected connection and every member of its list carry matching live
    generations. These are words of the initial state, before any calls. -/
structure ListOwner (b : Buffers) (w : Word) : Prop where
  live : ∃ i : Nat, i < (w (b.arena + 920)).toNat ∧
    b.connOffset = (w (b.arena + 912)).toNat + i * 2520 ∧
    ((w b.connection) >>> 32).truncate 32 = 1 ∧
    ∀ x ∈ b.slots, x.index.toNat < (w (b.arena + 936)).toNat ∧
      ((w (b.stream x.index)) >>> 32).truncate 32 = 1 ∧
      (w (b.stream x.index + 8)).toNat = i ∧
      (w (b.stream x.index + 16)).truncate 32 = (w b.connection).truncate 32

def pendingText (p : Profile) (b : Buffers) : Region := ⟨b.child .pending,imageExtent p⟩

structure PendingText (p : Profile) (b : Buffers) : Prop where
  valid : (pendingText p b).Valid
  fixed : ∀ v, (pendingText p b).Contains v → untouched p b v
  separate : (pendingText p b).Disjoint (b.code p)

def pendingSite (p : Profile) : Site p := ⟨0,by cases p <;> decide⟩

abbrev PendingLog := List Quic.Expected.AppPending.Baseline.Access

def withPending {S : Type} (rest : Children S) (run : S → S → Prop)
    (cert : S → S → PendingLog → Prop) : Children S where
  Log := Sum PendingLog rest.Log
  run k s t := match k with
    | .pending => run s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .pending,.inl es => cert s t es
    | .pending,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

def pendingCharge {α : Type} (charge : α → Nat) : Sum PendingLog α → Nat :=
  Sum.elim List.length charge

end Quic.FramesOut.Registered

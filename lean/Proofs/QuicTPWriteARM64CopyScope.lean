import Proofs.QuicTPWriteScope
import Proofs.QuicTPWriteARM64Loop

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {i off n : Nat}
open Quic.Put24.Contract (Profile)

theorem moveBound (k : Fin 8) : moveBase k ≤ 584 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {m : Quic.HeapAlloc.Bytes}

theorem walkStepScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes os.profile a.b m ptr xs)
    (hi : i < xs.length) (fit : off + i < 88) :
    Scoped os.profile a.b (walkStep ptr a.b k off i) := by
  unfold walkStep
  have g := e.geometry
  have max := moveBound k
  have span : (a.b.code os.profile).size = 644 := by cases os <;> rfl
  have src : reads os.profile a.b (source ptr i) 1 :=
    (wire.scope i hi).elim Or.inl (fun hit => .inr (.inr (.inr hit)))
  have dst := g.packetByte fit
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (src))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) (singleAccess (.inr (.inl ⟨dst.1,dst.2⟩)))) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) noAccess) ?_
  exact Scoped.empty

theorem walkScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes os.profile a.b m ptr xs)
    (hi : i + n ≤ xs.length) (fit : off + xs.length ≤ 88) :
    Scoped os.profile a.b (walkLog ptr a.b k off i n) := by
  induction n generalizing i with
  | zero =>
    rw [walkLog]
    exact Scoped.empty
  | succ n ih =>
    rw [walkLog]
    exact (walkStepScope e k wire (by omega) (by omega)).append (ih (by omega))

theorem walkLength (b : Buffers) (ptr : Address) (k : Fin 8) (off i n : Nat) :
    (walkLog ptr b k off i n).length = 4 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [walkLog,List.length_append,ih]
    have len : (walkStep ptr b k off i).length = 4 := rfl
    omega

end Quic.TPWrite.ARM64

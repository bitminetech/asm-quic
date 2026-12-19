import Proofs.QuicTPWriteScope
import Proofs.QuicTPWriteX86Loop

namespace Quic.TPWrite.X86_64

open X86
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {i off n : Nat}
open Quic.Put24.Contract (Profile)

theorem moveBound (k : Fin 8) : moveBase k ≤ 591 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {m : Quic.HeapAlloc.Bytes}

theorem walkStepScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes os.profile a.b m ptr xs)
    (hi : i < xs.length) (fit : off + i < 88) :
    Scoped os.profile a.b (walkStep ptr a.b k off i) := by
  unfold walkStep
  have g := e.geometry
  have max := moveBound k
  have span : (a.b.code os.profile).size = 620 := by cases os <;> rfl
  have src : reads os.profile a.b (source ptr i) 1 :=
    (wire.scope i hi).elim Or.inl (fun hit => .inr (.inr (.inr hit)))
  have dst := g.packetByte fit

  have pair : ∀ op ∈ [(.read,source ptr i,1),(.write,dest a.b (off + i),1)],
      Allowed os.profile a.b op := by
    intro op hit
    rcases List.mem_cons.mp hit with rfl|last
    · exact src
    · obtain rfl := List.mem_singleton.mp last
      exact .inr (.inl ⟨dst.1,dst.2⟩)
  refine Scoped.cons (g.observed (by rw [span];omega) (by decide) pair) ?_
  exact Scoped.empty

theorem walkScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes os.profile a.b m ptr xs)
    (hi : i + n ≤ xs.length) (fit : off + xs.length ≤ 88) :
    Scoped os.profile a.b (walkLog ptr a.b k off i n) := by
  induction n generalizing i with
  | zero =>
    rw [walkLog]
    have max := moveBound k
    refine Scoped.cons (e.geometry.observed (by rw [size];omega) (by decide) noAccess) ?_
    exact Scoped.empty
  | succ n ih =>
    rw [walkLog]
    exact (walkStepScope e k wire (by omega) (by omega)).append (ih (by omega))

theorem walkLength (b : Buffers) (ptr : Address) (k : Fin 8) (off i n : Nat) :
    (walkLog ptr b k off i n).length = n + 1 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [walkLog,List.length_append,ih]
    have len : (walkStep ptr b k off i).length = 1 := rfl
    omega

end Quic.TPWrite.X86_64

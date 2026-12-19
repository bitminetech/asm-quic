import Proofs.QuicTPWriteScope
import Proofs.QuicTPWriteRISCV64Loop

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {i off n : Nat}
open Quic.Put24.Contract (Profile)

theorem moveBound (k : Fin 8) : moveBase k ≤ 410 := by
  rcases fin8 k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

variable {m : Quic.HeapAlloc.Bytes}

theorem walkStepScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes .linuxRV a.b m ptr xs)
    (hi : i < xs.length) (fit : off + i < 88) :
    Scoped .linuxRV a.b (walkStep ptr a.b k off i) := by
  unfold walkStep
  have g := e.geometry
  have max := moveBound k
  have span : (a.b.code .linuxRV).size = 464 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  have src : reads .linuxRV a.b (source ptr i) 1 :=
    (wire.scope i hi).elim Or.inl (fun hit => .inr (.inr (.inr hit)))
  have dst := g.packetByte fit
  refine Scoped.cons (g.observed (by rw [span];have := (fw (moveBase k + 2)).2;omega) (fw (moveBase k + 2)).1 (singleAccess (src))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (moveBase k + 6)).2;omega) (fw (moveBase k + 6)).1 (singleAccess (.inr (.inl ⟨dst.1,dst.2⟩)))) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (moveBase k + 10)).2;omega) (fw (moveBase k + 10)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (moveBase k + 12)).2;omega) (fw (moveBase k + 12)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (moveBase k + 14)).2;omega) (fw (moveBase k + 14)).1 noAccess) ?_
  refine Scoped.cons (g.observed (by rw [span];have := (fw (moveBase k + 16)).2;omega) (fw (moveBase k + 16)).1 noAccess) ?_
  exact Scoped.empty

theorem walkScope (e : Loaded l a) (k : Fin 8) (wire : FromBytes .linuxRV a.b m ptr xs)
    (hi : i + n ≤ xs.length) (fit : off + xs.length ≤ 88) :
    Scoped .linuxRV a.b (walkLog ptr a.b k off i n) := by
  induction n generalizing i with
  | zero =>
    rw [walkLog]
    exact Scoped.empty
  | succ n ih =>
    rw [walkLog]
    exact (walkStepScope e k wire (by omega) (by omega)).append (ih (by omega))

theorem walkLength (b : Buffers) (ptr : Address) (k : Fin 8) (off i n : Nat) :
    (walkLog ptr b k off i n).length = 6 * n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [walkLog,List.length_append,ih]
    have len : (walkStep ptr b k off i).length = 6 := rfl
    omega

end Quic.TPWrite.RISCV64

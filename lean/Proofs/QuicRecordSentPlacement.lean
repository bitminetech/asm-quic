import Proofs.QuicRecordSentProgress

namespace Quic.RecordSent.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in outputBytes)

variable {p : Profile} {b : Buffers} {m n orig r : Bytes} {x : Input} {v : Address}

def Mirror (n : Nat) (a b : Bytes) := ∀ i < n, a i = b i

def placed (b : Buffers) (orig r : Bytes) : Bytes :=
  fun i => if b.state.toNat ≤ i ∧ i < b.state.toNat + b.extent then r (i-b.state.toNat) else orig i

theorem placed_arena (h : b.arena.Contains v) :
    placed b orig r v.toNat = r (v.toNat - b.state.toNat) :=
  if_pos h

theorem placed_input (g : Geometry p b) (h : b.input.Contains v) :
    placed b orig r v.toNat = orig v.toNat :=
  if_neg (g.eventApart (by simp : b.arena ∈ _) v h)

theorem View.placed_view (g : Geometry p b)
    (event : ∀ v : Address, b.input.Contains v → n v.toNat = orig v.toNat)
    (arena : Mirror b.extent (view n b.state) r) :
    View b n (placed b orig r) := by
  intro v hit
  rcases hit with input|state
  · exact (event v input).trans (placed_input g input).symm
  rw [placed_arena state]
  change b.state.toNat ≤ v.toNat ∧ v.toNat < b.state.toNat + b.extent at state
  have eq := arena (v.toNat - b.state.toNat) (by omega)
  rwa [view,Nat.add_sub_of_le state.1] at eq

theorem View.arena (h : View b n (placed b orig r)) (g : Geometry p b) :
    Mirror b.extent (view n b.state) r := by
  intro i hi
  have pos : (b.state + BitVec.ofNat 64 i).toNat = b.state.toNat + i :=
    offset_nat g.state (d := i) (w := 1) hi (by decide)
  have hit : b.arena.Contains (b.state + BitVec.ofNat 64 i) :=
    offset_in g.state (a := b.state) (w := b.extent) ⟨Nat.le_refl _,Nat.le_refl _⟩ hi
  have eq := (h _ (.inr hit)).trans (placed_arena hit)
  rw [pos,Nat.add_sub_cancel_left] at eq
  exact eq

theorem View.original (h : View b n (placed b orig x.arena)) (g : Geometry p b)
    (a : Agrees b orig x) : View b n orig := by
  intro v hit
  refine (h _ hit).trans ?_
  rcases hit with input|state
  · exact placed_input g input
  rw [placed_arena state]
  change b.state.toNat ≤ v.toNat ∧ v.toNat < b.state.toNat + b.extent at state
  have eq := a.state (v.toNat - b.state.toNat) (by omega)
  rw [view,Nat.add_sub_of_le state.1] at eq
  exact eq.symm

end Quic.RecordSent.Registered

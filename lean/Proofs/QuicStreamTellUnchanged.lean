import Proofs.QuicStreamTellGate
import Proofs.QuicStreamTellOutput

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written wordWritten submem)

structure Unchanged (p : Profile) (b : Buffers) (m t : Bytes) : Prop where
  flag : wordAt t b.freed = 0
  rest : ∀ x : Address, ¬ (b.scratch p).Contains x → ¬ b.output.Contains x →
    t x.toNat = m x.toNat

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)}

theorem Installed.zero (h : Installed p b m t slots) (publish : u = written t b.freed 0) :
    Unchanged p b m u := by
  subst u
  refine ⟨wordWritten _ _ _,?_⟩
  intro x off away
  unfold written HeapAlloc.Write.apply
  exact (if_neg away).trans (h.outside x off)

theorem Unchanged.preserved (h : Unchanged p b m t) (g : Geometry p b) (x : Address)
    (hit : b.state.Contains x ∨ b.list.Contains x) : t x.toNat = m x.toNat := by
  have first := List.pairwise_cons.mp g.apart
  have second := List.pairwise_cons.mp first.2
  apply h.rest
  · intro inside
    have stack := submem (Geometry.scratchStack p b) inside
    exact hit.elim (fun v => first.1 _ (by simp) x v stack) (fun v => second.1 _ (by simp) x v stack)
  · intro out
    exact hit.elim (fun v => first.1 _ (by simp) x v out) (fun v => second.1 _ (by simp) x v out)

end Quic.StreamTell.Registered

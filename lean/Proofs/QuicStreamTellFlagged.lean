import Expected.QuicStreamTellRetired
import Proofs.QuicStreamTellUnchanged

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written wordWritten submem)

structure Flagged (p : Profile) (b : Buffers) (m t : Bytes) (flag : Bool) : Prop where
  value : wordAt t b.freed = if flag then 1 else 0
  rest : ∀ x : Address, ¬ (b.scratch p).Contains x → ¬ b.output.Contains x →
    t x.toNat = m x.toNat

variable {p : Profile} {b : Buffers} {m t u : Bytes} {slots : List (Nat × Address)} {flag : Bool}

theorem Unchanged.flagged (h : Unchanged p b m t) : Flagged p b m t false :=
  ⟨h.flag,h.rest⟩

theorem Installed.one (h : Installed p b m t slots) (publish : u = written t b.freed 1) :
    Flagged p b m u true := by
  subst u
  refine ⟨wordWritten _ _ _,?_⟩
  intro x off away
  unfold written HeapAlloc.Write.apply
  exact (if_neg away).trans (h.outside x off)

theorem Flagged.preserved (h : Flagged p b m t flag) (g : Geometry p b) (x : Address)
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

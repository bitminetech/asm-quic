import Expected.QuicV2Baseline
import Proofs.QuicV2Linked
import Proofs.QuicV2Reference

namespace Quic.V2.Registered
open Quic.Put24.Contract (Profile)
open Quic.SetLossTimer.RFC9002 (First)

theorem complete {p : Profile} (m : Model p) (leaf : m.callee) (total : Total m) :
    Baseline.Equal (requirements m) := by
  have every : Every m := by
    intro a t ret
    obtain ⟨u,es,w⟩ := total a
    obtain rfl := First.unique ret w.first
    exact ⟨es,w⟩
  have reference : Reference m := fun a t h => (every a t h).choose_spec.result
  have sufficient : Sufficient m := by
    intro a t ret enough
    obtain ⟨fields,r⟩ := both_fit _ enough
    have h := reference a t ret
    rw [Matches,r] at h
    exact h.1
  have independent : Independent m := by
    intro a b eq t u h g
    have r := reference a t h
    have s := reference b u g
    refine ⟨?_,r,s⟩
    unfold Matches at r s
    rw [eq] at r
    cases k : result (m.input b) <;> rw [k] at r s
    · exact r.2.1.trans s.2.1.symm
    · exact r.1.trans s.1.symm
  have rollback : Rollback m := by
    intro a t ret no
    have h := reference a t ret
    unfold Matches at h
    split at h
    · exact (no h.1).elim
    · exact h.2.2
  have same : Control m := by
    intro a b h t u x y l r
    rw [l.observed,r.observed,h]
  have costs : Costs m := by
    intro a b h t u x y l r rc ec
    rw [same a b h t u x y l r]
  exact ⟨reference,sufficient,reference,independent,rollback,⟨rollback,every⟩,
    every,every,every,every,every,every,every,⟨leaf,Linked.bound p,every⟩,
    every,every,every,⟨total,every⟩,total,same,same,same,costs,
    ⟨independent,same⟩,costs,every,⟨rollback,every⟩,every,every⟩

end Quic.V2.Registered

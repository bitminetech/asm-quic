import Proofs.QuicConnFreeSite
import Proofs.QuicConnFreeRoom

namespace Quic.ConnFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapFree.Registered (Event inside Leases permitted)

variable {profile : Profile} {p : Buffers} {r : Region} {v : Address} {n : Nat}

theorem subvalid (valid : r.Valid) (fit : inside r v n) :
    (Region.mk v n).Valid := Nat.le_trans fit.2 valid

theorem submem (fit : inside r v n) {x : Address} (hit : (Region.mk v n).Contains x) :
    r.Contains x := by
  unfold inside at fit
  unfold Region.Contains at *
  dsimp only at hit
  omega

theorem subinside (fit : inside r v n) {x : Address} {w : Nat}
    (hit : inside (Region.mk v n) x w) : inside r x w := by
  unfold inside at *
  dsimp only at hit
  omega

structure Nested (profile : Profile) (p : Buffers) (child : HeapFree.Registered.Buffers)
    (code stack : Nat) : Prop where
  state : child.state = p.state
  extent : child.extent = p.extent
  codeRegion : Region.mk child.entry code = p.callee profile
  arg : inside (p.stackRead profile) child.offset 8
  frame : inside (p.stackRead profile) child.stack stack
  aligned : child.offset.toNat % 8 = 0
  apart : child.stack.toNat + stack ≤ child.offset.toNat
  back : (p.code profile).Contains child.continuation

variable {q : HeapFree.Registered.Buffers} {text stack : Nat}

theorem Nested.leases (g : Geometry profile p) (f : Nested profile p q text stack) :
    Leases q text stack := by
  have arg : q.offsetRegion.Valid := subvalid g.stackValid f.arg
  have saved := subvalid g.stackValid f.frame
  have state : q.stateRegion = p.stateRegion := by
    unfold HeapFree.Registered.Buffers.stateRegion Buffers.stateRegion
    rw [f.state, f.extent]
  have image : p.callee profile ∈ p.images profile := Part.member .heap profile p
  have stk := g.stateApart _ List.mem_cons_self
  constructor
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact state.symm ▸ g.stateValid
    · exact arg
    · rw [f.codeRegion]
      exact g.codeValid _ image
    · exact saved
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · rw [f.state]; exact g.aligned.1
    · exact f.aligned
  · intro r hr
    rw [state]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact fun x hs hit => stk x hs (submem f.arg hit)
    · rw [f.codeRegion]
      exact g.stateApart _ (List.mem_cons_of_mem _ image)
    · exact fun x hs hit => stk x hs (submem f.frame hit)
  · intro r hr x hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · rw [f.codeRegion]
      exact g.stackApart _ image x (submem f.arg hit)
    · exact fun bad => (Nat.not_lt_of_ge (Nat.le_trans f.apart hit.1)) bad.2
  · rw [f.codeRegion]
    intro bad
    have eq := g.unique_part (k := .wrapper) (j := .heap) f.back bad
    cases eq

theorem Nested.scope (f : Nested profile p q text stack) {es : List Event}
    (allowed : ∀ e ∈ es, permitted q text stack e) : Scoped profile p es := by
  have state : q.stateRegion = p.stateRegion := by
    unfold HeapFree.Registered.Buffers.stateRegion Buffers.stateRegion
    rw [f.state, f.extent]
  intro e he
  obtain ⟨pc, data⟩ := allowed e he
  rw [f.codeRegion] at pc
  refine ⟨⟨_, Part.member .heap profile p, pc⟩, ?_⟩
  rintro ⟨op, a, w⟩ member
  have grant := data _ member
  cases op
  · rcases grant with h | h | h
    · exact Or.inl (state ▸ h)
    · exact Or.inr (Or.inr (subinside f.arg h))
    · exact Or.inr (Or.inr (subinside f.frame h))
  · exact Or.inl (state ▸ grant)

end Quic.ConnFree.Registered

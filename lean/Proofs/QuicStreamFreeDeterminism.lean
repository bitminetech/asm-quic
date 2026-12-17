import Expected.QuicStreamFreeExecution

namespace Quic.StreamFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapFree.Registered (Event)

variable {S : Type} {cpu : Engine S} {profile : Profile} {p : Buffers}
  {s u t : S} {xs ys : List Event} {c d : Part → S → Prop}

theorem Part.member (part : Part) (profile : Profile) (p : Buffers) :
    part.region profile p ∈ p.images profile := by
  cases part <;> simp [Part.region, Buffers.images]

theorem Geometry.unique_part {k j : Part} {pc : Address} (g : Geometry profile p)
    (left : (k.region profile p).Contains pc)
    (right : (j.region profile p).Contains pc) : k = j := by
  have pair := g.codeApart
  simp only [Buffers.images, List.pairwise_cons, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    false_implies, implies_true] at pair
  cases k <;> cases j <;> try rfl
  all_goals simp only [Part.region] at left right
  all_goals simp only [Region.Disjoint] at pair; grind

theorem Path.append (x : Path cpu profile p c xs s u)
    (y : Path cpu profile p c ys u t) : Path cpu profile p c (xs ++ ys) s t := by
  induction x with
  | nil => exact y
  | cons cur region step check _ ih => exact .cons cur region step check (ih y)

theorem Path.forget (x : Path cpu profile p c xs s t) :
    Path cpu profile p (fun _ _ => True) xs s t := by
  induction x with
  | nil => exact .nil _
  | cons cur region step _ _ ih => exact .cons cur region step trivial ih

theorem Geometry.no_step {part : Part} {e : Event} (g : Geometry profile p)
    (pc : cpu.pc s = some p.ret) (atPC : cpu.pc s = some e.pc)
    (site : (part.region profile p).Contains e.pc) : False := by
  have eq := Option.some.inj (atPC.symm.trans pc)
  exact g.returnSeparate _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (part.member profile p))) (eq ▸ site)

theorem Path.first_return (g : Geometry profile p) (det : Deterministic cpu)
    (x : Path cpu profile p c xs s u) (y : Path cpu profile p d ys s t)
    (back : cpu.pc u = some p.ret) (back' : cpu.pc t = some p.ret) :
    xs = ys ∧ u = t := by
  induction x generalizing ys with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,rfl⟩
    | cons cur region _ _ _ => exact False.elim (g.no_step back cur region)
  | @cons s u v part e es cur region step _ _ ih =>
    cases y with
    | nil => exact False.elim (g.no_step back' cur region)
    | @cons _ w _ other f _ cur' region' step' _ tail =>
      have same := Option.some.inj (cur'.symm.trans cur)
      have eq : part = other := g.unique_part region (same ▸ region')
      subst other
      obtain ⟨rfl, rfl⟩ := det _ _ _ _ _ _ _ step step'
      obtain ⟨rfl, rfl⟩ := ih tail back
      exact ⟨rfl, rfl⟩

end Quic.StreamFree.Registered

import Expected.QuicStreamTellExecution

namespace Quic.StreamTell.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

variable {S : Type} {cpu : Engine S} {c : Children S} {p : Profile} {b : Buffers}
variable {s u t : S}

theorem Path.append {xs ys : List Event} (a : Path cpu p b xs s u)
    (d : Path cpu p b ys u t) : Path cpu p b (xs ++ ys) s t := by
  induction a with
  | nil => exact d
  | cons pc sel one _ ih => exact .cons pc sel one (ih d)

structure Separate (p : Profile) (b : Buffers) : Prop where
  outside : ∀ k, used p k → ¬ (b.code p).Contains (b.child k)
  unique : ∀ k j, used p k → used p j → b.child k = b.child j → k = j
  stop : ¬ (b.code p).Contains b.ret
  resume : ∀ k, used p k → b.child k ≠ b.ret

theorem Geometry.separate (g : Geometry p b) : Separate p b :=
  ⟨g.childEntry, g.distinct, g.returns _ (by simp [Buffers.regions]), g.childReturns⟩

def Forces (cpu : Engine S) (p : Profile) (b : Buffers) (c : Children S) (s t : S) :=
  ∀ u, First cpu p b c s u ↔ First cpu p b c t u

theorem forces_step (live : cpu.pc s ≠ some b.ret)
    (next : Next cpu p b c s t) (only : ∀ u, Next cpu p b c s u → t = u) :
    Forces cpu p b c s t := by
  intro u
  refine ⟨?_, .more live next⟩
  intro first
  cases first with
  | done ret => exact (live ret).elim
  | more _ step tail => exact (only _ step).symm ▸ tail

theorem Forces.trans (a : Forces cpu p b c s t) (d : Forces cpu p b c t u) :
    Forces cpu p b c s u := fun v => (a v).trans (d v)

theorem Path.forces {es} (path : Path cpu p b es s t) (sep : Separate p b)
    (det : Deterministic cpu) (c : Children S) : Forces cpu p b c s t := by
  induction path with
  | nil => exact fun _ => Iff.rfl
  | cons pc sel instr _ ih =>
    refine Forces.trans (forces_step ?_ (.one pc sel instr) ?_) ih
    · intro stop
      exact sep.stop (Option.some.inj (pc.symm.trans stop) ▸ sel)
    · intro u nxt
      cases nxt with
      | one _ _ other => exact (det _ _ _ _ _ _ instr other).2
      | child k active addr _ => exact (sep.outside k active (Option.some.inj (pc.symm.trans addr) ▸ sel)).elim

theorem Route.forces {es} (r : Route cpu p b c es s t) (sep : Separate p b)
    (det : Deterministic cpu) : Forces cpu p b c s t := by
  induction r with
  | block path _ => exact path.forces sep det c
  | append _ _ a d => exact a.trans d
  | call k active addr run _ only =>
    refine forces_step (fun stop => sep.resume k active (Option.some.inj (addr.symm.trans stop)))
      (.child k active addr run) ?_
    intro u nxt
    cases nxt with
    | one pc sel _ => exact (sep.outside k active (Option.some.inj (pc.symm.trans addr) ▸ sel)).elim
    | child j enabled here other =>
      have eq := sep.unique k j active enabled (Option.some.inj (addr.symm.trans here))
      subst j
      exact only _ other

theorem Route.complete {es} (r : Route cpu p b c es s t) (sep : Separate p b)
    (det : Deterministic cpu) (stop : cpu.pc t = some b.ret) :
    First cpu p b c s t ∧ ∀ u, First cpu p b c s u → t = u := by
  have iff := r.forces sep det
  refine ⟨(iff _).mpr (.done stop), ?_⟩
  intro u other
  cases (iff _).mp other with
  | done => rfl
  | more live _ _ => exact (live stop).elim

end Quic.StreamTell.Registered

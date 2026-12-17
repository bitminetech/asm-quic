import Proofs.QuicConnFreeBridge
import Proofs.QuicConnFreeAway

namespace Quic.ConnFree
namespace Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (Event)

variable {S : Type} {profile : Profile} {p : Buffers} {q : StreamFree.Registered.Buffers}
  {cpu : Engine S} {child : StreamFree.Registered.Engine S}
  {check : Part → S → Prop} {grant : StreamFree.Registered.Part → S → Prop}

/-- Child instructions retire under the very same architectural relation
    inside the parent. The entry grant is needed only for the first PC. -/
theorem liftPath (maps : Includes profile p q)
    (same : ∀ part base s e u,
      child.instruction part base s e u → cpu.instruction (embed part) base s e u)
    (pc : ∀ s, child.pc s = cpu.pc s)
    (other : ∀ part s, grant part s → part ≠ .wrapper → check (embed part) s)
    (later : ∀ s, cpu.pc s ≠ some q.entry → check .stream s)
    {es s t} (path : StreamFree.Registered.Path child profile q grant es s t)
    (noEntry : Avoid q es.tail) (entry : check .stream s) :
    Path cpu profile p check es s t := by
  have lift : ∀ {xs a b}, StreamFree.Registered.Path child profile q grant xs a b →
      (∀ e ∈ xs, e.pc ≠ q.entry) → Path cpu profile p check xs a b := by
    intro xs a b h
    induction h with
    | nil => exact fun _ => .nil _
    | @cons a u t part event tail current selected fetched safe _ ih =>
      intro avoid
      rw [maps.region] at selected fetched
      rw [pc] at current
      refine .cons (part := embed part) current selected (same _ _ _ _ _ fetched) ?_
        (ih fun e hit => avoid e (List.mem_cons_of_mem _ hit))
      by_cases eq : part = .wrapper
      · subst part
        exact later a (fun hit => avoid _ List.mem_cons_self (Option.some.inj (current.symm.trans hit)))
      · exact other part a safe eq
  cases path with
  | nil => exact .nil _
  | @cons a u t part event tail current selected fetched safe rest =>
    rw [maps.region] at selected fetched
    rw [pc] at current
    refine .cons (part := embed part) current selected (same _ _ _ _ _ fetched) ?_ (lift rest noEntry)
    by_cases eq : part = .wrapper
    · subst part
      exact entry
    · exact other part _ safe eq

end Registered

end Quic.ConnFree

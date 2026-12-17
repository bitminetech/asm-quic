import Expected.QuicShellNowPath

namespace Quic.ShellNow
open Quic.Baseline
open Quic.Winsock (Engine)
open Quic.HeapFree.Registered (Event inside)
variable {S : Type} {eng : Engine S} {p : Key}

theorem Segment.unique {s t u : S} {xs ys : List Event}
    (left : Segment eng p s xs t) (right : Segment eng p s ys u) : xs = ys ∧ t = u := by
  induction left generalizing ys with
  | stop s endPC =>
    cases right with
    | stop => exact ⟨rfl,rfl⟩
    | next loc => exact False.elim (loc endPC)
  | next loc run _ ih =>
    cases right with
    | stop _ endPC => exact False.elim (loc endPC)
    | next _ run' tail =>
      rw [run] at run'
      cases run'
      obtain ⟨rfl,rfl⟩ := ih tail
      exact ⟨rfl,rfl⟩

theorem Segment.step {a} {s u t : S} {es : List Event} {ev : Event}
    (g : Geometry a p) (here : p.localCode a (eng.pc s))
    (run : eng.step s = some (ev,u)) (tail : Segment eng p u es t) :
    Segment eng p s (ev::es) t :=
  .next (by
    rintro (eq | ⟨q,eq⟩)
    · exact g.returns (eq ▸ here)
    · exact g.external q (eq ▸ here)) run tail

end Quic.ShellNow

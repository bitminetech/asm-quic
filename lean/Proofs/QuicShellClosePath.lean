import Expected.QuicShellClosePath

namespace Quic.ShellClose
open Quic.Baseline
open Quic.HeapFree.Registered (Event)

variable {S : Type} {os : OS} {eng : Engine S} {ret : Address}
  {s u t : S} {xs ys : List Action} {post : List Word → S → Prop}

theorem Executes.all (h : Executes os eng ret s xs post) {vs}
    (r : Run os eng ret s ys vs t) : ys = xs ∧ post vs t := by
  induction h generalizing ys vs t with
  | done back out =>
    cases r with
    | done => exact ⟨rfl,out⟩
    | step ne | invoke ne => exact False.elim (ne back)
  | step ne run _ ih =>
    cases r with
    | done back => exact False.elim (ne back)
    | invoke _ bad => rw [run] at bad; cases bad
    | step _ step tail =>
      rw [run] at step
      cases step
      obtain ⟨rfl,out⟩ := ih tail
      exact ⟨rfl,out⟩
  | invoke ne run _ _ _ ih =>
    cases r with
    | done back => exact False.elim (ne back)
    | step _ bad => rw [run] at bad; cases bad
    | invoke _ step ok reply tail =>
      rw [run] at step
      cases step
      obtain ⟨rfl,out⟩ := ih _ ok _ reply tail
      exact ⟨rfl,out⟩

theorem Executes.possible (h : Executes os eng ret s xs post) :
    ∃ vs t, Run os eng ret s xs vs t := by
  induction h with
  | done back => exact ⟨[],_,.done back⟩
  | step ne run _ ih =>
    obtain ⟨vs,t,tail⟩ := ih
    exact ⟨vs,t,.step ne run tail⟩
  | invoke ne run _ avail _ ih =>
    have ok : Allowed os 0 := by unfold Allowed; split <;> exact .inl rfl
    obtain ⟨u,rep⟩ := avail 0 ok
    obtain ⟨vs,t,tail⟩ := ih 0 ok u rep
    exact ⟨0::vs,t,.invoke ne run ok rep tail⟩

theorem Executes.mono (h : Executes os eng ret s xs post) {other : List Word → S → Prop}
    (strength : ∀ vs t, post vs t → other vs t) : Executes os eng ret s xs other := by
  induction h generalizing other with
  | done back out => exact .done back (strength _ _ out)
  | step ne run _ ih => exact .step ne run (ih strength)
  | invoke ne run ready avail _ ih =>
    exact .invoke ne run ready avail fun v ok u reply =>
      ih v ok u reply fun vs t out => strength (v::vs) t out

/-- A deterministic internal segment does not cross an OS operation or
    the caller's return PC. It can therefore prefix any total continuation. -/
inductive Segment (eng : Engine S) (ret : Address) : S → List Action → S → Prop where
  | nil (s) : Segment eng ret s [] s
  | next {s u t e es} (loc : eng.pc s ≠ some ret)
      (run : eng.step s = some (.cpu e u)) (tail : Segment eng ret u es t) :
      Segment eng ret s (.cpu e :: es) t

theorem Segment.append (h : Segment eng ret s xs u) (k : Segment eng ret u ys t) :
    Segment eng ret s (xs ++ ys) t := by
  induction h with
  | nil => exact k
  | next loc run _ ih => exact .next loc run (ih k)

theorem Segment.thenRun (h : Segment eng ret s xs u) (k : Executes os eng ret u ys post) :
    Executes os eng ret s (xs ++ ys) post := by
  induction h with
  | nil => exact k
  | next loc run _ ih => exact .step loc run (ih k)

end Quic.ShellClose

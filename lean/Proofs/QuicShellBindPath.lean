import Expected.QuicShellBindPath

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.HeapFree.Registered (Event)

variable {S : Type} {eng : Engine S} {ret : Address}
  {s u t : S} {xs ys : List Action} {cs : List Query} {post : S → Prop}

theorem Executes.all (h : Executes eng ret s cs xs post)
    (r : Run eng ret s cs ys t) : ys = xs ∧ post t := by
  induction h generalizing ys t with
  | done back out =>
    cases r with
    | done => exact ⟨rfl,out⟩
    | step ne => exact False.elim (ne back)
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
    | invoke _ step reply tail =>
      rw [run] at step
      cases step
      obtain ⟨rfl,out⟩ := ih _ reply tail
      exact ⟨rfl,out⟩

theorem Executes.possible (h : Executes eng ret s cs xs post) :
    ∃ t, Run eng ret s cs xs t := by
  induction h with
  | done back => exact ⟨_,.done back⟩
  | step ne run _ ih =>
    obtain ⟨t,tail⟩ := ih
    exact ⟨t,.step ne run tail⟩
  | invoke ne run _ avail _ ih =>
    obtain ⟨u,rep⟩ := avail
    obtain ⟨t,tail⟩ := ih u rep
    exact ⟨t,.invoke ne run rep tail⟩

theorem Executes.calls (h : Executes eng ret s cs xs post) :
    xs.filterMap Action.call = cs := by
  induction h with
  | done => rfl
  | step _ _ _ ih => exact ih
  | invoke _ _ _ avail _ ih =>
    obtain ⟨u,rep⟩ := avail
    exact congrArg (List.cons _) (ih u rep)

theorem Executes.mono (h : Executes eng ret s cs xs post) {other : S → Prop}
    (strength : ∀ t, post t → other t) : Executes eng ret s cs xs other := by
  induction h with
  | done back out => exact .done back (strength _ out)
  | step ne run _ ih => exact .step ne run (ih strength)
  | invoke ne run ready avail _ ih => exact .invoke ne run ready avail fun t h => ih t h strength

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

theorem Segment.thenRun (h : Segment eng ret s xs u) (k : Executes eng ret u cs ys post) :
    Executes eng ret s cs (xs ++ ys) post := by
  induction h with
  | nil => exact k
  | next loc run _ ih => exact .step loc run (ih k)



theorem expand_effects (a : ShellSend.Peer) (xs : List ShellBind.Request) :
    (xs.flatMap (expand a)).filterMap Query.effect = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.filterMap_append,ih]
    cases x <;> rfl

theorem effects (w : ShellBind.Input) (x : ShellBind.Attempt) :
    (script w x).filterMap Query.effect = x.calls := by
  unfold script
  rw [List.filterMap_append,expand_effects]
  cases x.outcome <;> simp [Query.effect]

end Quic.ShellUDP.Bind

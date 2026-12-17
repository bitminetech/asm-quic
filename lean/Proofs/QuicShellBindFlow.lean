import Proofs.QuicShellBindRoute
import Proofs.QuicShellBindTotal

namespace Quic.ShellUDP.Bind
open Quic.ShellBind (Input Replies Allowed attempt Outcome)
open Quic.Put24.Contract (Profile Load)

variable {a : Profile} (m : Model a) (p : Key) (s : m.CPU)
  (w : Input) (e : Replies)

def Block (q : Query) (xs : List Action) (next : m.CPU → Prop) :=
  ∀ qs ys post, (∀ t, next t → Executes (m.engine p e) p.ret t qs ys post) →
    Executes (m.engine p e) p.ret s (q :: qs) (xs ++ ys) post

structure Flow (atPoint : Point → m.CPU → Prop) : Prop where
  beginFull : 4 ≤ w.sockets.length →
    ∃ t, Segment (m.engine p e) p.ret s (beginPlan p a) t ∧ atPoint (.done .full) t
  beginRoom : w.sockets.length < 4 →
    ∃ t, Segment (m.engine p e) p.ret s (beginPlan p a ++ initializePlan p a) t ∧
      atPoint (first (platform a)) t
  next : w.sockets.length < 4 → ∀ o u v q t, Hop (platform a) w e o u q v → atPoint u t →
    Block m p t e q (one a p w.sockets.length w.address.family o q) (atPoint v)
  finish : ∀ o t, (attempt (platform a) w e).outcome = o → atPoint (.done o) t →
    Executes (m.engine p e) p.ret t [] (finalStatus a p o ++ finishPlan p a) (m.Post p s w e)

variable {m p s w e} {atPoint : Point → m.CPU → Prop}

theorem Flow.walk (h : Flow m p s w e atPoint) (room : w.sockets.length < 4)
    {u o qs t} (r : Route (platform a) w e o u qs) (start : atPoint u t)
    (out : (attempt (platform a) w e).outcome = o) :
    Executes (m.engine p e) p.ret t qs
      (qs.flatMap (one a p w.sockets.length w.address.family o) ++
       (finalStatus a p o ++ finishPlan p a)) (m.Post p s w e) := by
  induction r generalizing t with
  | done => exact h.finish _ _ out start
  | next step _ ih =>
    rw [List.flatMap_cons,List.append_assoc]
    exact h.next room _ _ _ _ _ step start _ _ _ (fun _ hu => ih hu)

theorem Flow.execute (h : Flow m p s w e atPoint) (use : m.plan = plan a)
    (grants : Allowed (platform a) w e) :
    Executes (m.engine p e) p.ret s (script w (attempt (platform a) w e))
      (m.actions p w e) (m.Post p s w e) := by
  unfold Model.actions
  rw [use]
  simp only [view,plan]
  by_cases room : w.sockets.length < 4
  · obtain ⟨t,start,ready⟩ := h.beginRoom room
    have nz : (attempt (platform a) w e).outcome ≠ .full := by
      have term := (ShellBind.ownership grants).1.terminal (Nat.not_le.mpr room)
      rcases term with h|h|⟨_,_,_,h|h⟩ <;> rw [h] <;> intro bad <;> cases bad
    rw [if_neg nz,List.append_assoc _ (finalStatus _ _ _),List.append_assoc]
    exact start.thenRun (h.walk room (attemptRoute _ _ _ grants room) ready rfl)
  · obtain ⟨t,start,ready⟩ := h.beginFull (Nat.le_of_not_lt room)
    have full : attempt (platform a) w e = ⟨[],.full⟩ := by
      rw [attempt,if_pos (Nat.le_of_not_lt room)]
    have last := h.finish .full t (by rw [full]) ready
    simpa [full,script,finalStatus] using start.thenRun last

theorem complete (use : m.plan = plan a)
    (verify : ∀ (l : Load a) p s w e, m.Entry l p s w e →
      Geometry .bind a p ∧ ∃ points, Flow m p s w e points) : m.Total := by
  intro l p s w e entry
  obtain ⟨g,points,h⟩ := verify l p s w e entry
  exact ⟨within use g entry.2.1.valid entry.2.2,h.execute use entry.2.2⟩

end Quic.ShellUDP.Bind

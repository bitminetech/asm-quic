import Proofs.QuicStreamOutFinish
import Proofs.QuicStreamOutMoveLoss
import Proofs.QuicStreamOutLift
import Expected.QuicStreamOutRemoveCall

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {q t : State} {orig : Bytes} {plan : StreamFrame.Plan}
    {x y : StreamFrame.Result}

def resumed (b : Buffers) (q : State) (ans : StreamFrame.Result) :=
  {afterFrame b q (lossJob q) ans with losses := q.losses.advance ans.report.1}

theorem resumed_eq (b : Buffers) (q : State) (ans : StreamFrame.Result) :
    resumed b q ans =
      if ans.report.1 < (lossJob q).count then moveHead (afterFrame b q (lossJob q) ans) ans.report.1
      else deleteHead (moveHead (afterFrame b q (lossJob q) ans) ans.report.1) :=
  (nextLoss_eq (afterFrame b q (lossJob q) ans) ans.report.1).symm

theorem resumed_prior (prior : Prior b.q q) (eq : frameResult b orig q (lossJob q) = x) :
    Prior b.q (resumed b q x) := by
  have room := afterWithin prior.toWithin eq
  exact ⟨⟨room.room,room.slots⟩,prior.stream,prior.connection⟩

theorem resumed_valid (valid : ValidLoss b q) (ans : StreamFrame.Result) :
    ValidLoss b (resumed b q ans) :=
  Losses.Valid.advance valid _

theorem sameJob (states : Same q t) : lossJob q = lossJob t := by
  simp only [lossJob,states.losses]

theorem sameResume (states : Same q t)
    (agree : StreamFrame.SameOutput
      (request b.q q (lossJob q).offset (lossJob q).count (lossJob q).fin) x y) :
    Same (resumed b q x) (resumed b t y) := by
  have h := sameAfterFrame (b := b) (job := lossJob q) states agree
  rw [sameJob states] at h
  unfold resumed
  rw [sameJob states]
  exact ⟨h.flags,by simp only [states.losses,agree.metadata.2.1],h.sent,h.conn,h.gate,h.packet,h.length⟩

theorem retryStopped (fail : retry b.q (originalView b orig) q = none) :
    reply (frameResult b orig q (lossJob q)) ≠ .sent := by
  have eq := attemptFrame b orig q (lossJob q)
  change retry b.q (originalView b orig) q = _ at eq
  rw [fail] at eq
  cases tag : frameResult b orig q (lossJob q) <;> rw [tag] at eq <;> first | contradiction | decide

theorem retrySent (ok : retry b.q (originalView b orig) q = some (t,plan)) :
    reply (frameResult b orig q (lossJob q)) = .sent ∧
    advanced q t plan = resumed b q (frameResult b orig q (lossJob q)) := by
  have eq := attemptFrame b orig q (lossJob q)
  change retry b.q (originalView b orig) q = _ at eq
  rw [ok] at eq
  cases tag : frameResult b orig q (lossJob q) <;> rw [tag] at eq <;> try contradiction
  cases eq
  exact ⟨rfl,rfl⟩

variable {S α β : Type} {cpu : Engine S} {p : Profile} {s u : S} {c : Children S}
  {xs : List (Observation c.Log)}

theorem Route.only (run : Route cpu p b c xs s u) (permit : Callee → Prop)
    (allowed : ∀ k s t, c.run k s t → permit k) : OnlyCalls permit xs := by
  induction run with
  | block => exact .steps _ _
  | call k _ _ go _ _ =>
    intro j x hit
    simp only [List.mem_singleton,Observation.nested.injEq] at hit
    exact hit.1.symm ▸ allowed k _ _ go
  | append _ _ left right => exact left.append right

theorem costRelabel (f : α → β) (charge : α → Nat) (next : β → Nat)
    (agree : ∀ x, next (f x) = charge x) (ys : List (Observation α)) :
    cost next (ys.map (relabel f)) = cost charge ys := by
  unfold cost
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  cases x with
  | step => rfl
  | nested => exact agree _

end Quic.StreamOut.Registered

import Expected.QuicShellCloseModel
import Proofs.QuicShellClosePath
import Proofs.QuicPut24Contract

namespace Quic.ShellClose
open Quic.Baseline
open Quic.Put24.Contract (Profile)

private theorem ids (os : OS) (fds : List Word) (answers : List Answers)
    (h : answers.length = fds.length) :
    (List.zipWith (fun fd a => handoff (record os fd a)) fds answers).map
      (fun r => r.report.fd) = fds := by
  induction fds generalizing answers with
  | nil => rfl
  | cons fd rest ih =>
    cases answers with
    | nil => simp at h
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      exact congrArg (List.cons fd) (ih xs h)

namespace Model
variable {a : Profile} {m : Model a}

theorem Total.all (h : m.Total) :
    m.Every fun p s w xs vs t =>
      xs = m.plan p w.sockets ∧ m.Within p w ∧ m.Post p s w vs t := by
  intro l p s w xs vs t entry run
  obtain ⟨safe,exec⟩ := h l p s w entry
  obtain ⟨actual,out⟩ := exec.all run
  exact ⟨actual,safe,out⟩

theorem Total.plane (h : m.Total) : m.Plane := by
  intro l p s w xs vs t entry run
  obtain ⟨actual,safe,_⟩ := h.all l p s w xs vs t entry run
  exact ⟨actual,safe⟩

theorem Total.ownership (h : m.Total) : m.Ownership := by
  intro l p s w xs vs t entry run
  obtain ⟨actual,safe,out⟩ := h.all l p s w xs vs t entry run
  obtain ⟨answers,res⟩ := out.output
  refine ⟨by rw [actual,safe.calls],entry.permitted.2.1,answers,res,
    ids _ _ _ res.size,fun win => ?_⟩
  simpa only [if_pos win] using entry.permitted.2.2.1

theorem Total.observe (h : m.Total) {α : Type} (cost : List Action → α) :
    m.Observation cost := by
  intro l k p s u w x y vs us t v e f r q
  rw [(h.plane l p s w x vs t e r).1,(h.plane k p u w y us v f q).1]

theorem Total.equal (h : m.Total) : Equal m.requirements := by
  have out : m.Returns := fun l p s w xs vs t e r => (h.all l p s w xs vs t e r).2.2.output
  have frame : m.Preserved := fun l p s w xs vs t e r => (h.all l p s w xs vs t e r).2.2.frame
  have abi := fun l p s w xs vs t e r => (h.all l p s w xs vs t e r).2.2.abi
  have rollback : m.Rollback := by
    intro l p s w xs vs t entry run bad
    obtain ⟨_,res⟩ := out l p s w xs vs t entry run
    exact False.elim (bad res.status)
  have progress : m.Progress := ⟨h,h.plane,fun l p s w e => (h l p s w e).2.possible⟩
  have effect : m.Interaction := ⟨progress,h.ownership,out⟩
  have bounds := And.intro frame h.plane
  have disclosure := And.intro effect (And.intro h.plane frame)
  have trace := h.observe id
  have timing := fun cost : List Action → Nat => h.observe cost
  exact ⟨out,progress,out,⟨out,frame⟩,rollback,⟨h.ownership,rollback⟩,bounds,⟨bounds,effect⟩,
    ⟨progress,effect⟩,effect,effect,effect,effect,effect,
    ⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,⟨bounds,effect⟩,effect,progress,
    ⟨progress,effect⟩,disclosure,trace,trace,timing,disclosure,timing,effect,
    ⟨rollback,effect⟩,effect,effect⟩

end Model
end Quic.ShellClose

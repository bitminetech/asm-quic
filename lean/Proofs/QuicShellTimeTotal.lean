import Expected.QuicShellTimeModel
import Proofs.QuicShellTimePath
import Proofs.QuicPut24Contract

namespace Quic.ShellTime
open Quic.Baseline
open Quic.Put24.Contract (Profile)

namespace Model
variable {r : Routine} {a : Profile} {m : Model r a}

theorem Total.all (h : m.Total) :
    m.Every fun p s w xs t =>
      xs = m.actions p w ∧ m.Within p w ∧ m.Post p s w t := by
  intro l p s w xs t entry run
  obtain ⟨safe,exec⟩ := h l p s w entry
  obtain ⟨actual,out⟩ := exec.all run
  exact ⟨actual,safe,out⟩

theorem Total.plane (h : m.Total) : m.Plane := by
  intro l p s w xs t entry run
  obtain ⟨actual,safe,_⟩ := h.all l p s w xs t entry run
  exact ⟨actual,safe⟩

theorem Total.calls (h : m.Total) : m.Calls := by
  intro l p s w xs t entry run
  rw [(h.plane l p s w xs t entry run).1,(h l p s w entry).2.calls,w.queries]

theorem Total.observe (h : m.Total) {α : Type} (cost : List Action → α) :
    m.Observation cost := by
  intro l k p s u w v x y t z e f deadline same r q
  rw [(h.plane l p s w x t e r).1,(h.plane k p u v y z f q).1]
  unfold actions
  rw [deadline,same]

theorem Total.equal (h : m.Total) : Equal m.requirements := by
  have out : m.Returns := fun l p s w xs t e r => (h.all l p s w xs t e r).2.2.output
  have frame : m.Preserved := fun l p s w xs t e r => (h.all l p s w xs t e r).2.2.frame
  have abi := fun l p s w xs t e r => (h.all l p s w xs t e r).2.2.abi
  have rollback : m.Rollback := by
    intro l p s w xs t entry run bad
    have res := out l p s w xs t entry run
    exact ⟨res.failure (fun zero => bad (res.status.trans (congrArg some zero))),
      frame l p s w xs t entry run⟩
  have progress : m.Progress := ⟨h,h.plane,fun l p s w e => (h l p s w e).2.possible⟩
  have effect : m.Interaction := ⟨progress,h.calls,out⟩
  have bounds := And.intro frame h.plane
  have disclosure := And.intro effect (And.intro h.plane frame)
  have trace := h.observe id
  have timing := fun cost : List Action → Nat => h.observe cost
  exact ⟨out,progress,out,⟨out,frame⟩,rollback,⟨h.calls,rollback⟩,bounds,⟨bounds,effect⟩,
    ⟨progress,effect⟩,effect,effect,effect,effect,effect,
    ⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,⟨bounds,effect⟩,effect,progress,
    ⟨progress,effect⟩,disclosure,trace,trace,timing,disclosure,timing,effect,
    ⟨rollback,effect⟩,effect,effect⟩

end Model
end Quic.ShellTime

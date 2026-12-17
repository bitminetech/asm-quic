import Expected.QuicShellBindModel
import Proofs.QuicShellBindPath
import Proofs.QuicPut24Contract

namespace Quic.ShellUDP.Bind
open Quic.Baseline
open Quic.Put24.Contract (Profile)

namespace Model
variable {a : Profile} {m : Model a}

theorem Total.all (h : m.Total) :
    m.Every fun p s w env xs t =>
      xs = m.actions p w env ∧ m.Within p w env ∧ m.Post p s w env t := by
  intro l p s w env xs t entry run
  obtain ⟨safe,exec⟩ := h l p s w env entry
  obtain ⟨actual,out⟩ := exec.all run
  exact ⟨actual,safe,out⟩

theorem Total.plane (h : m.Total) : m.Plane := by
  intro l p s w env xs t entry run
  obtain ⟨actual,safe,_⟩ := h.all l p s w env xs t entry run
  exact ⟨actual,safe⟩

theorem Total.calls (h : m.Total) : m.Calls := by
  intro l p s w env xs t entry run
  rw [(h.plane l p s w env xs t entry run).1,(h l p s w env entry).2.calls]
  exact effects _ _

theorem Total.observe (h : m.Total) {α : Type} (cost : List Action → α) :
    m.Observation cost := by
  intro l k p s u w v env env2 x y t z e f same r q
  rw [(h.plane l p s w env x t e r).1,(h.plane k p u v env2 y z f q).1]
  unfold actions
  rw [same]

theorem Total.equal (h : m.Total) : Equal m.requirements := by
  have out : m.Returns := fun l p s w env xs t e r => (h.all l p s w env xs t e r).2.2.output
  have frame : m.Preserved := fun l p s w env xs t e r => (h.all l p s w env xs t e r).2.2.frame
  have abi := fun l p s w env xs t e r => (h.all l p s w env xs t e r).2.2.abi
  have rollback : m.Rollback := by
    intro l p s w env xs t entry run nz
    have eq := out l p s w env xs t entry run
    have ov := (h l p s w env entry).1.resources
    obtain ⟨empty,same,untouched⟩ := ov.rollback (fun z => nz (eq.status.trans (congrArg some z)))
    have bytes := eq.written
    unfold Published at bytes
    rw [untouched] at bytes
    exact ⟨bytes,(h.calls l p s w env xs t entry run).trans empty,same⟩
  have progress : m.Progress := ⟨h,h.plane,fun l p s w env e => (h l p s w env e).2.possible⟩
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
end Quic.ShellUDP.Bind

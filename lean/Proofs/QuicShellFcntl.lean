import Expected.QuicShellFcntlModel
import Proofs.QuicPut24Contract
import Proofs.QuicShellFcntlPath

namespace Quic.ShellFcntl.Model
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load)

variable {a : Arch} (m : Model a)

structure Post (p : Key) (s : m.CPU) (code : BitVec 32) (t : m.CPU) : Prop where
  pc : (m.engine p).pc t = p.ret
  abi : m.abi s t
  status : m.status t = 0
  output : m.output p t = code.zeroExtend 64
  frame : ∀ v, ¬ p.changes a v → m.read t v = m.read s v

structure Arrival (p : Key) (s u : m.CPU) : Prop where
  prefixRun : Segment (m.engine p) p s (m.lead p) u
  pc : (m.engine p).pc u = p.api
  ready : m.ready p u
  args : m.arguments u = m.descriptor p s
  possible : ∀ code, Allowed code → ∃ v, m.reply p u code v
  finish : ∀ code, Allowed code → ∀ v, m.reply p u code v →
    ∃ t, Segment (m.engine p) p v (m.tail p) t ∧ m.Post p s code t

def Verified := ∀ l p s, m.loaded l p s → m.Within p ∧ ∃ u, m.Arrival p s u

variable {m}

theorem Verified.total (proof : m.Verified) : m.Total := by
  intro l p s w entry
  obtain ⟨safe,u,arr⟩ := proof l p s entry.1
  refine ⟨safe,u,arr.prefixRun,arr.pc,arr.ready,arr.args,fun code valid =>
    ⟨arr.possible code valid,?_⟩⟩
  intro v reply
  obtain ⟨t,path,out⟩ := arr.finish code valid v reply
  exact ⟨t,path,out.pc⟩

theorem Verified.all (proof : m.Verified) :
    m.Every fun p s _ h t _ =>
      m.Post p s h.code t ∧ h.operation = m.descriptor p s ∧
      h.before = m.lead p ∧ h.after = m.tail p ∧ m.Within p := by
  intro l p s w h t w' entry run
  obtain ⟨safe,u,arr⟩ := proof l p s entry.1
  obtain ⟨x,v,pre,_,args,ok,reply,_,tail,_⟩ := run
  obtain ⟨before,rfl⟩ := pre.unique arr.prefixRun
  obtain ⟨y,path,out⟩ := arr.finish h.code ok v reply
  obtain ⟨after,rfl⟩ := tail.unique path
  exact ⟨out,args.trans arr.args,before,after,safe⟩

theorem Verified.plane (proof : m.Verified) : m.Plane :=
  fun l p s w h t w' x y => (proof.all l p s w h t w' x y).2.2

theorem Verified.observe (proof : m.Verified) {α : Type} (cost : List Event → List Event → α) :
    m.Observation cost := by
  intro l l' p s w h t u x y j z v e r f q
  obtain ⟨l1,l2,_⟩ := proof.plane l p s w h t u e r
  obtain ⟨r1,r2,_⟩ := proof.plane l' p x y j z v f q
  rw [l1,l2,r1,r2]

theorem Verified.returns (proof : m.Verified) : m.Returns := by
  intro l p s w h t w' e r
  obtain ⟨o,arg,_⟩ := proof.all l p s w h t w' e r
  obtain ⟨_,_,_,_,_,_,_,world,_⟩ := r
  rw [o.status,o.output,world,arg]
  rfl

theorem Verified.handoff (proof : m.Verified) : m.Handoff := by
  intro l p s w h t w' e r
  have arg := (proof.all l p s w h t w' e r).2.1
  obtain ⟨_,_,_,_,_,_,_,world,_⟩ := r
  refine ⟨arg,?_,world.trans (by rw [arg])⟩
  rw [world]
  simp only [effect]
  split <;> rfl

theorem Verified.rollback (proof : m.Verified) : m.Rollback :=
  fun l p s w h t w' e r bad => False.elim (bad (proof.all l p s w h t w' e r).1.status)

theorem Verified.equal (proof : m.Verified) : Equal m.requirements := by
  have out := proof.returns
  have safe := proof.plane
  have cover := proof.total
  have frame : m.Preserved := fun l p s w h t w' x y => (proof.all l p s w h t w' x y).1.frame
  have abi := fun l p s w h t w' x y => (proof.all l p s w h t w' x y).1.abi
  have rollback := proof.rollback
  have effect : m.Interaction := ⟨cover,proof.handoff,out⟩
  have bounds := And.intro frame safe
  have progress := And.intro cover safe
  have disclosure := And.intro effect (And.intro safe frame)
  have trace := proof.observe Prod.mk
  have timing := fun cost : List Event → List Event → Nat => proof.observe cost
  exact ⟨out,cover,out,⟨out,frame⟩,rollback,⟨proof.handoff,rollback⟩,bounds,⟨bounds,effect⟩,
    ⟨progress,effect⟩,effect,effect,effect,effect,effect,
    ⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,⟨bounds,effect⟩,effect,progress,
    ⟨progress,effect⟩,disclosure,trace,trace,timing,disclosure,timing,effect,
    ⟨rollback,effect⟩,effect,effect⟩

end Quic.ShellFcntl.Model

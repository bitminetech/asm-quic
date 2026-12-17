import Expected.QuicShellNowModel
import Proofs.QuicShellNowPath
import Proofs.QuicPut24Contract

namespace Quic.ShellNow.Model
open Quic.Baseline
open Quic.Winsock (Arch)
open Quic.HeapFree.Registered (Event)

variable {a : Arch} (m : Model a)

structure Post (p : Key) (s : m.CPU) (r : Reading) (t : m.CPU) : Prop where
  pc : (m.engine p).pc t = p.ret
  abi : m.abi s t
  status : m.status t = 0
  output : m.output p t = result r
  frame : ∀ v, ¬ p.changes a v → m.read t v = m.read s v

structure Second (p : Key) (s v x : m.CPU) (r : Reading) : Prop where
  path : Segment (m.engine p) p v (m.middle p) x
  pc : (m.engine p).pc x = p.api .frequency
  ready : m.ready .frequency p x
  possible : ∃ y, m.reply .frequency p x r.frequency y
  finish : ∀ y, m.reply .frequency p x r.frequency y →
    ∃ t, Segment (m.engine p) p y (m.tail p) t ∧ m.Post p s r t

structure First (p : Key) (s u : m.CPU) : Prop where
  path : Segment (m.engine p) p s (m.lead p) u
  pc : (m.engine p).pc u = p.api .counter
  ready : m.ready .counter p u
  possible : ∀ r : Reading, Valid r → ∃ v, m.reply .counter p u r.ticks v
  resume : ∀ r : Reading, Valid r → ∀ v, m.reply .counter p u r.ticks v →
    ∃ x, m.Second p s v x r

def Verified := ∀ l p s, m.loaded l p s → m.Within p ∧ ∃ u, m.First p s u

variable {m}

theorem Verified.total (proof : m.Verified) : m.Total := by
  intro l p s entry
  obtain ⟨safe,u,f⟩ := proof l p s entry
  refine ⟨safe,u,f.path,f.pc,f.ready,fun r valid => ⟨f.possible r valid,?_⟩⟩
  intro v reply
  obtain ⟨x,g⟩ := f.resume r valid v reply
  refine ⟨x,g.path,g.pc,g.ready,g.possible,?_⟩
  intro y reply'
  obtain ⟨t,path,out⟩ := g.finish y reply'
  exact ⟨t,path,out.pc⟩

theorem Verified.all (proof : m.Verified) :
    m.Every fun p s h t =>
      m.Post p s h.sample t ∧ h.before = m.lead p ∧
      h.between = m.middle p ∧ h.after = m.tail p ∧ m.Within p := by
  intro l p s h t entry run
  obtain ⟨safe,u,f⟩ := proof l p s entry
  obtain ⟨ok,w,v,x,y,pre,_,counter,mid,_,freq,tail,_⟩ := run
  obtain ⟨before,rfl⟩ := pre.unique f.path
  obtain ⟨z,g⟩ := f.resume h.sample ok v counter
  obtain ⟨between,rfl⟩ := mid.unique g.path
  obtain ⟨last,path,out⟩ := g.finish y freq
  obtain ⟨after,rfl⟩ := tail.unique path
  exact ⟨out,before,between,after,safe⟩

theorem Verified.plane (proof : m.Verified) : m.Plane :=
  fun l p s h t x y => (proof.all l p s h t x y).2

theorem Verified.observe (proof : m.Verified) {α : Type}
    (cost : List Event → List Event → List Event → α) : m.Observation cost := by
  intro l l' p s h t x j z e r f q
  obtain ⟨l1,l2,l3,_⟩ := proof.plane l p s h t e r
  obtain ⟨r1,r2,r3,_⟩ := proof.plane l' p x j z f q
  rw [l1,l2,l3,r1,r2,r3]

theorem Verified.equal (proof : m.Verified) : Equal m.requirements := by
  have out : m.Returns := by
    intro l p s h t x y
    have o := (proof.all l p s h t x y).1
    exact ⟨o.status,o.output⟩
  have safe := proof.plane
  have cover := proof.total
  have frame : m.Preserved := fun l p s h t x y => (proof.all l p s h t x y).1.frame
  have abi := fun l p s h t x y => (proof.all l p s h t x y).1.abi
  have rollback : m.Rollback := fun l p s h t x y bad => False.elim (bad (out l p s h t x y).1)
  have effect : m.Interaction := ⟨cover,out,safe⟩
  have bounds := And.intro frame safe
  have progress := And.intro cover safe
  have disclosure := And.intro effect (And.intro safe frame)
  have trace := proof.observe (fun b c d => (b,c,d))
  have timing := fun cost : List Event → List Event → List Event → Nat => proof.observe cost
  exact ⟨out,cover,out,⟨out,frame⟩,rollback,⟨effect,rollback⟩,bounds,⟨bounds,effect⟩,
    ⟨progress,effect⟩,effect,effect,effect,effect,effect,
    ⟨Quic.Put24.Contract.direct_target_after_slide _,abi⟩,⟨bounds,effect⟩,effect,progress,
    ⟨progress,effect⟩,disclosure,trace,trace,timing,disclosure,timing,effect,
    ⟨rollback,effect⟩,effect,effect⟩

end Quic.ShellNow.Model

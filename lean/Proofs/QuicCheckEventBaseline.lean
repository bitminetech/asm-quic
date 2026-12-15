import Proofs.QuicCheckEventSimulation

namespace Quic.CheckEvent
open Quic.Baseline (Equal)
open Quic.Slot.Registered (Obs)
open Quic.Put24.Contract (Profile LoadPreserved)
open Quic.SetLossTimer.RFC9002 (First)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {p : Profile} (m : Model p) (make : Args → Blocks)

def log (c : m.Call) := (make (args m c)).start ++
  routeLog (make (args m c)) (planRoom (args m c).count (fields m c))

theorem expected_eq (c : m.Call) : expected m c =
    (planRoom (args m c).count (fields m c)).value (fields m c) :=
  (correct _ _).symm

theorem certify (sims : ∀ c, Simulation m c (make (args m c))) :
    Equal (requirements m) := by
  have runs (c : m.Call) : ∃ t, Witness m c t (log m make c) := by
    let sim := sims c
    obtain ⟨s,pre,ready⟩ := sim.enter
    obtain ⟨t,path,⟨abi,frame,stop,ok,out⟩,cost⟩ := sim.runRoom ready
    have run := sim.append pre path
    refine ⟨t,⟨sim.progress run,stop⟩,run,?_,abi,frame,ok,out.trans (expected_eq m c).symm,?_⟩
    · rw [log,List.length_append]
      have := (make (args m c)).startBound
      omega
    · unfold expected reference
      dsimp only
      split <;> simp
  have all (c : m.Call) (t : m.State) (r : Returned m c t) : Witness m c t (log m make c) := by
    obtain ⟨u,w⟩ := runs c
    rw [First.unique r w.first]
    exact w
  have total : Total m := by
    intro c
    obtain ⟨t,h⟩ := runs c
    exact ⟨t,_,h⟩
  have every : Every m := fun c t r => ⟨_,all c t r⟩
  have results : Results m := fun c t r => ⟨(all c t r).result,(all c t r).frame⟩
  have rollback : Rollback m := fun c t r _ => (all c t r).frame
  have independent : Independent m := by
    intro c d pos data t u x y
    have same : expected m c = expected m d := by rw [expected_eq,expected_eq,pos,data]
    have a := (all c t x).result
    have b := (all d u y).result
    exact ⟨a.1.trans b.1.symm,a.2.1.trans (same.trans b.2.1.symm)⟩
  have obs {α : Type} (f : List Obs → α) : Observation m f := by
    intro c d h t u x y
    refine ⟨_,_,all c t x,all d u y,?_⟩
    unfold log
    obtain ⟨a,b⟩ := h
    rw [a] at b ⊢
    rw [public_control b]
  have load : LoadPreserved p := by
    intro l
    rw [l.callIdentity,l.entryIdentity,BitVec.add_assoc,BitVec.add_comm l.slide,← BitVec.add_assoc,l.linkedTarget]
  exact ⟨results,every,results,independent,rollback,⟨results,every⟩,
    every,⟨results,every⟩,every,every,every,⟨results,every⟩,⟨results,every⟩,
    ⟨bound p,load,every⟩,every,every,every,⟨total,every⟩,total,
    obs id,obs id,obs id,fun _ => obs _,⟨results,obs id⟩,fun _ => obs _,every,every,every,every⟩

end Quic.CheckEvent

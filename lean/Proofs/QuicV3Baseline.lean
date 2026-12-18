import Proofs.QuicV3Simulation

namespace Quic.V3
open Quic.Baseline (Equal)
open Quic.Slot.Registered (Obs)
open Quic.Put24.Contract (Profile LoadPreserved)
open Quic.SetLossTimer.RFC9002 (First)
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {p : Profile} (m : Model p) (make : Args → Blocks)

def log (c : m.Call) := trace make (args m c) (selectors (args m c) (bytesAt m c) 3 (args m c).first)

theorem realize (sims : ∀ c, Simulation m c (make (args m c))) (c : m.Call) : ∃ t, Witness m c t (log m make c) := by
  let sim := sims c
  obtain ⟨s,pre,ready⟩ := sim.start
  obtain ⟨t,path,abi,frame,stop,out,enough,cost⟩ := sim.fields ready (m.data c).ordered
  have run := sim.append pre path
  refine ⟨t,⟨sim.progress run,stop⟩,run,?_,abi,frame,?_,enough⟩
  · change ((make (args m c)).enter ++ script m c (make (args m c)) 3 (args m c).first).length ≤ _
    rw [List.length_append]
    have := (make (args m c)).setupBound
    omega
  · unfold After at out
    change (match expected m c with
      | .ok (vs,next) => vs.length = 3 ∧ next ≤ (args m c).stop ∧ m.status t = some 0 ∧
          Published (args m c) (m.word c t) ([] ++ vs ++ [BitVec.ofNat 64 next])
      | .error code => code = 2 ∧ m.status t = some 2) at out
    simpa only [Gives,List.nil_append] using out

theorem certify (sims : ∀ c, Simulation m c (make (args m c))) :
    Equal (requirements m) := by
  have runs := realize m make sims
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
    have same : expected m c = expected m d := by unfold expected;rw [pos,data]
    have a := (all c t x).result
    have b := (all d u y).result
    unfold Gives at a b
    rw [same] at a
    cases h : expected m d with
    | error code =>
      rw [h] at a b
      exact ⟨a.2.trans b.2.symm,fun ok => by rw [a.2] at ok;contradiction⟩
    | ok pair =>
      rw [h] at a b
      obtain ⟨vs,n⟩ := pair
      obtain ⟨len,_,ok,pa⟩ := a
      obtain ⟨_,_,ok',pb⟩ := b
      refine ⟨ok.trans ok'.symm,fun _ j hj => ?_⟩
      have lt : j < (vs ++ [BitVec.ofNat 64 n]).length := by simpa [len] using hj
      exact (pa j lt).trans (pb j lt).symm
  have obs {α : Type} (f : List Obs → α) : Observation m f := by
    intro c d h t u x y
    refine ⟨_,_,all c t x,all d u y,?_⟩
    unfold log
    rw [h.2,h.1]
  have load : LoadPreserved p := by
    intro l
    rw [l.callIdentity,l.entryIdentity,BitVec.add_assoc,BitVec.add_comm l.slide,← BitVec.add_assoc,l.linkedTarget]
  exact ⟨results,every,results,independent,rollback,⟨results,every⟩,
    every,⟨results,every⟩,every,every,every,⟨results,every⟩,⟨results,every⟩,
    ⟨incoming p,load,every⟩,every,every,every,⟨total,every⟩,total,
    obs id,obs id,obs id,fun _ => obs _,⟨results,obs id⟩,fun _ => obs _,every,every,every,every⟩

end Quic.V3

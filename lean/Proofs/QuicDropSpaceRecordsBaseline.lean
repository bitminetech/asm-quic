import Expected.QuicDropSpaceRecordsBaseline
import Proofs.QuicDropSpaceRecordsAfter

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Registered
open Quic.Put24.Contract (Load Profile)
open Quic.SetLossTimer.RFC9002 (First)
variable {p : Profile} {a : Input} {l : Layout a.q a.r} {loan : Loan}

theorem logicalSlot {r : Ring} (head : r.head < r.capacity) {i : Nat} (hi : i < r.capacity) :
    logical r (r.slot i) = i := by
  unfold logical Ring.slot RingTidy.slot
  by_cases wrap : r.head + i < r.capacity
  · rw [Nat.mod_eq_of_lt wrap]
    split <;> omega
  · have eq : r.head+i = r.head+i-r.capacity+r.capacity := by omega
    have lt : r.head+i-r.capacity < r.capacity := by omega
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt lt]
    split <;> omega

theorem activeSlot (v : Valid p a l loan) {i : Nat} (hi : i < a.r.count) :
    active a.key (a.r.slot i) = survivors (complete a.data a.q a.r) a.r (a.r.slot i) := by
  rw [liveAfter v.layout _ hi]
  have hd := v.layout.headLt (by omega)
  have cap := v.layout.ringOccupied
  simp only [active,Input.key,logicalSlot hd (i := i) (by omega),if_pos hi]
  rfl

theorem runCorrect (v : Valid p a l loan) :
    run a.data a.raw = (tidy (complete a.data a.q a.r) a.q a.r,0) :=
  completed _ _ _ v.request _ v.ring l v.layout

theorem equalOfTotal (m : Model p) (callees : m.callees) (total : Total m) :
    Baseline.Equal (requirements m) := by
  have every : Every m := by
    intro c t ret
    obtain ⟨u,es,w⟩ := total c
    obtain rfl := First.unique ret w.first
    exact ⟨es,w⟩
  have reference : Results m := fun c t h => (every c t h).choose_spec.result
  have independent : Independent m := by
    intro c d eq raw t u h g
    obtain ⟨st,_,rt⟩ := reference c t h
    obtain ⟨su,_,ru⟩ := reference d u g
    refine ⟨st.trans su.symm,?_⟩
    intro i hi
    rw [rt i (by omega),ru i (by omega),eq,raw]
  have rollback : Rollback m := by
    intro c t ret no
    exact (no (reference c t ret).1).elim
  have same : Control m := by
    intro c d h t u x y left right
    rw [left.trace,right.trace,h]
  have costs : Costs m := by
    intro c d h t u x y left right cost
    rw [same c d h t u x y left right]
  exact ⟨reference,reference,⟨reference,referenceFrame⟩,independent,rollback,every,
    every,every,every,every,every,every,every,⟨callees,every⟩,
    every,every,every,⟨total,every⟩,total,same,same,same,costs,
    ⟨reference,same⟩,costs,every,every,every,every⟩

end Registered

end Quic.DropSpaceRecords

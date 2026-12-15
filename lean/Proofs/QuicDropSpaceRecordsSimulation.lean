import Proofs.QuicDropSpaceRecordsBaseline

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Registered
variable {E S : Type}

/-- Split a retirement at the loop guard. A pass must execute an entire
record lookup, including the nested return, before advancing its index. -/
structure Simulation (a : Input) (z : Schedule E) (path : S → List E → S → Prop)
    (ready : Nat → Bytes → S → Prop) (final : Bytes → S → Prop) (entry : S) : Prop where
  append : ∀ {x y t u v}, path x u y → path y v t → path x (u ++ v) t
  init : ∃ y, path entry (z.setup a.key) y ∧ ready 0 a.data y
  turn : ∀ i, i < a.r.count → ∀ s, ready i (progress a.data a.q a.r i) s →
    ∃ y, path s (z.round a.key i) y ∧ ready (i+1) (iteration (progress a.data a.q a.r i) a.q a.r i) y
  exit : ∀ s, ready a.r.count (progress a.data a.q a.r a.r.count) s →
    ∃ t, path s (z.finish a.key) t ∧ final (tidy (complete a.data a.q a.r) a.q a.r) t
  initCost : (z.setup a.key).length ≤ 40
  turnCost : ∀ i, i < a.r.count → (z.round a.key i).length ≤ 96
  exitCost : (z.finish a.key).length ≤ 88 + 32*a.r.count

theorem Simulation.execute {a : Input} {z : Schedule E} {path : S → List E → S → Prop}
    {ready : Nat → Bytes → S → Prop} {final : Bytes → S → Prop} {entry : S}
    (proof : Simulation a z path ready final entry)
    {p : Quic.Put24.Contract.Profile} {l : Layout a.q a.r} {loan : Loan} (v : Valid p a l loan) :
    ∃ t, path entry (z.events a.key) t ∧ final (run a.data a.raw).1 t ∧
      (z.events a.key).length ≤ stepLimit p a.r := by
  have rounds (n : Nat) (hn : n ≤ a.r.count) :
      ∃ s, path entry (z.rounds a.key n) s ∧ ready n (progress a.data a.q a.r n) s ∧
        (z.rounds a.key n).length ≤ 40 + 96*n := by
    induction n with
    | zero =>
      obtain ⟨s,pth,r⟩ := proof.init
      rw [start]
      exact ⟨s,pth,r,proof.initCost⟩
    | succ n ih =>
      obtain ⟨s,pre,r,bd⟩ := ih (by omega)
      obtain ⟨t,post,r'⟩ := proof.turn n hn s r
      rw [progressStep v.layout a.data hn] at r'
      refine ⟨t,proof.append pre post,r',?_⟩
      rw [Schedule.rounds,List.length_append]
      have := proof.turnCost n hn
      omega
  obtain ⟨s,pre,r,bd⟩ := rounds a.r.count (by omega)
  obtain ⟨t,post,h⟩ := proof.exit s r
  rw [runCorrect v]
  refine ⟨t,proof.append pre post,h,?_⟩
  change (z.rounds a.key a.r.count ++ z.finish a.key).length ≤ 128 + 128*a.r.count
  rw [List.length_append]
  have := proof.exitCost
  omega

end Registered

end Quic.DropSpaceRecords

import Expected.QuicStreamCreditBaseline

namespace Quic.StreamCredit

open Baseline
open Quic.Put24.Contract (Load)

theorem offset_toNat (r : Region) (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    (address r.base i).toNat = r.base.toNat + i := by
  have noWrap : r.base.toNat + i < 2^64 := by unfold Region.Valid at valid; omega
  have offset : i < 2^64 := by omega
  simp [address, BitVec.toNat_add, Nat.mod_eq_of_lt noWrap, Nat.mod_eq_of_lt offset]

theorem offset_mem (r : Region) (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (address r.base i) := by
  unfold Region.Contains
  rw [offset_toNat r valid hi]
  omega

theorem offsets_apart (r q : Region) (hr : r.Valid) (hq : q.Valid)
    (apart : r.Disjoint q) {i j : Nat} (hi : i < r.size) (hj : j < q.size) :
    address r.base i ≠ address q.base j := by
  intro eq
  exact apart _ (offset_mem r hr hi) (eq.symm ▸ offset_mem q hq hj)

theorem fetch_fits (r : Region) (hr : r.Valid) {i w : Nat} (positive : 0 < w)
    (valid : i + w ≤ r.size) : Fits r (address r.base i) w := by
  unfold Fits
  rw [offset_toNat r hr (by omega)]
  omega

structure Completed {profile : Quic.Put24.Contract.Profile} (m : Model profile)
    (l : Load profile) (s : m.State) (es : List Access) (t : m.State) : Prop where
  statusOK : m.status t = status
  agrees : OutcomeAgrees m (m.key l s) t
  frame : Frame m (m.key l s) s t
  accesses : ∀ a ∈ es, Allowed profile (m.key l s) a
  abi : m.abi l s t
  bound : es.length ≤ 43
  effects : m.effects s t

theorem equal_of_execution {profile : Quic.Put24.Contract.Profile} (m : Model profile)
    (execute : ∀ l s, m.entry l s → ∃ es t, m.run l s es t ∧ Completed m l s es t)
    (deterministic : ∀ l s es fs t u, m.run l s es t → m.run l s fs u → es = fs ∧ t = u)
    (trace : TracePublic m) :
    Baseline.Equal (requirements m) := by
  have all : ∀ l s es t, m.entry l s → m.run l s es t → Completed m l s es t := by
    intro l s es t entry ran
    obtain ⟨fs, u, other, completed⟩ := execute l s entry
    obtain ⟨rfl, rfl⟩ := deterministic l s es fs t u ran other
    exact completed
  have success : Across m fun _ _ _ t => m.status t = status :=
    fun l s es t h r => (all l s es t h r).statusOK
  have capacity : Across m fun _ _ _ t => m.status t ≠ 1 := by
    intro l s es t h r
    rw [success l s es t h r]
    decide
  have outcome : Across m fun l s _ t => OutcomeAgrees m (m.key l s) t :=
    fun l s es t h r => (all l s es t h r).agrees
  have independent : ∀ l l' s s' es es' t t',
      m.entry l s → m.entry l' s' → m.run l s es t → m.run l' s' es' t' →
        let p := m.key l s
        m.key l' s' = p → readState (m.word t) p.buffers = readState (m.word t') p.buffers := by
    intro l l' s s' es es' t t' h h' r r'
    dsimp only
    intro same
    have o := outcome l s es t h r
    have o' : OutcomeAgrees m (m.key l' s') t' := outcome l' s' es' t' h' r'
    rw [same] at o'
    exact o.trans o'.symm
  have rollback : Across m fun l s _ t => Rollback m (m.key l s) s t :=
    fun l s es t h r fail => (fail (success l s es t h r)).elim
  have commits : Across m fun l s _ t =>
      OutcomeAgrees m (m.key l s) t ∧ Rollback m (m.key l s) s t :=
    fun l s es t h r => ⟨outcome l s es t h r, rollback l s es t h r⟩
  have footprint : Across m fun l s es t => Frame m (m.key l s) s t ∧
      ∀ a ∈ es, Allowed profile (m.key l s) a :=
    fun l s es t h r => ⟨(all l s es t h r).frame, (all l s es t h r).accesses⟩
  have abi : Across m fun l s _ t => m.abi l s t :=
    fun l s es t h r => (all l s es t h r).abi
  have bounded : (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m (fun _ _ es _ => es.length ≤ 43) := by
    refine ⟨?_, fun l s es t h r => (all l s es t h r).bound⟩
    intro l s h
    obtain ⟨es, t, r, _⟩ := execute l s h
    exact ⟨es, t, r⟩
  have disclosure : Across m fun l s _ t => OutcomeAgrees m (m.key l s) t ∧
      Frame m (m.key l s) s t :=
    fun l s es t h r => ⟨outcome l s es t h r, (footprint l s es t h r).1⟩
  have timing : TimingPublic m := by
    intro charge l l' s s' es es' t t' h h' r r' keys
    rw [trace l l' s s' es es' t t' h h' r r' keys]
  have interaction : Across m fun _ s _ t => m.effects s t :=
    fun l s es t h r => (all l s es t h r).effects
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro load
    rw [load.callIdentity, load.entryIdentity]
    calc
      load.linkedCall + load.slide + load.displacement =
          (load.linkedCall + load.displacement) + load.slide := by ac_rfl
      _ = _ := by rw [load.linkedTarget]
  exact ⟨success, capacity, outcome, independent, rollback, commits, footprint,
    ⟨footprint, interaction⟩, ⟨bounded, interaction⟩, interaction, interaction, interaction,
    interaction, interaction, ⟨loading, abi⟩, ⟨footprint, interaction⟩, interaction, bounded,
    ⟨bounded, interaction⟩, disclosure, trace, trace, timing, disclosure, timing, interaction,
    ⟨rollback, interaction⟩, interaction, interaction⟩

end Quic.StreamCredit

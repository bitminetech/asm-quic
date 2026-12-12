import Std.Tactic.BVDecide
import Expected.QuicAppPendingBaseline

namespace Quic.AppPending.Baseline

set_option linter.unusedSimpArgs false

open Quic.Baseline
open Quic.Expected.AppPending
open Quic.Expected.AppPending.Baseline

theorem address_contains (r : Region) (valid : r.Valid) {i : Nat} (hi : i < r.size) :
    r.Contains (address r.base i) := by
  have noWrap : r.base.toNat + i < 2^64 := by
    have := valid
    unfold Region.Valid at this
    omega
  have small : i < 2^64 := by omega
  simp [Region.Contains, address, BitVec.toNat_add, Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt noWrap]
  omega

theorem byteFrame (m : ByteMemory) (a : Arguments) (value : Address)
    (valid : a.outputRegion.Valid) (p : Address) (outside : ¬a.outputRegion.Contains p) :
    write64 m a.output value p = m p := by
  unfold write64
  apply if_neg
  intro hi
  have eq : address a.output (p - a.output).toNat = p := by
    unfold address
    rw [BitVec.ofNat_toNat]
    bv_omega
  apply outside
  rw [← eq]
  exact address_contains _ valid hi

private theorem byteLow (m : ByteMemory) (a : Address) :
    (read64 m a).truncate 8 = m a := by
  simp only [read64, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, List.foldl_cons,
    List.foldl_nil, Nat.reduceMul, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  rw [BitVec.truncate]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [BitVec.zeroExtend, BitVec.getLsbD_shiftLeft]

theorem readOwnOutput (m : ByteMemory) (a v : Address) :
    read64 (write64 m a v) a = v := by
  unfold read64 write64
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldl_cons, List.foldl_nil, Nat.reduceMul]
  have sub (i : Nat) : (a + BitVec.ofNat 64 i - a).toNat = i % 2^64 := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  simp only [sub, Nat.reduceMod, Nat.reduceLT, if_pos, Nat.reduceMul]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
    j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
    j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨
    j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨
    j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨
    j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨
    j = 56 ∨ j = 57 ∨ j = 58 ∨ j = 59 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]

theorem portableOutput (m : ByteMemory) (base stop sp : Address)
    (a : Arguments) (slots : List Address) :
    expected m a.state a.offset a.selector slots = (publicInputs base stop sp a m slots).expected := by
  let conn := connection m (connectionAddress m a.state a.offset)
  let table := tableAddress m a.state
  let streams := fun i => stream m (slotAddress table i)
  let scrub := fun (s : Quic.Reference.AppPending.Stream) =>
    {s with lost := (s.lost.truncate 8).zeroExtend 64}
  let view : Address → PublicSlot := fun i => ⟨read64 m (slotAddress table i + 24), (streams i).id,
        (streams i).flags, m (slotAddress table i + 128), (streams i).sent,
        (streams i).written, (streams i).limit⟩
  have viewSpec (i : Address) : (view i).reference = scrub (streams i) := by
    simp [view, PublicSlot.reference, scrub, streams, stream, byteLow]
  change (if Quic.Reference.AppPending.pending conn (slots.map streams) (read64 m a.selector) then 1 else 0) =
    (if Quic.Reference.AppPending.pending conn
      ((slots.map view).map PublicSlot.reference) (read64 m a.selector) then 1 else 0)
  rw [List.map_map]
  have mapped : PublicSlot.reference ∘ view = scrub ∘ streams := funext viewSpec
  rw [mapped]
  have scrubReady (st : Quic.Reference.AppPending.Stream) :
      Quic.Reference.AppPending.ready conn (scrub st) = Quic.Reference.AppPending.ready conn st := by
    simp [Quic.Reference.AppPending.ready, Quic.Reference.AppPending.streamControl,
      Quic.Reference.AppPending.retransmit, Quic.Reference.AppPending.finWanted,
      Quic.Reference.AppPending.newBytes, scrub, ← BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64),
      BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth]
  have scrubPiggyback (st : Quic.Reference.AppPending.Stream) :
      Quic.Reference.AppPending.piggyback (scrub st) = Quic.Reference.AppPending.piggyback st := by
    simp [Quic.Reference.AppPending.piggyback, Quic.Reference.AppPending.streamControl,
      Quic.Reference.AppPending.retransmit, Quic.Reference.AppPending.finWanted,
      Quic.Reference.AppPending.newBytes, scrub, ← BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64),
      BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_setWidth]
  simp only [Quic.Reference.AppPending.pending, List.any_map, Function.comp_def,
    scrubReady, scrubPiggyback]

end Quic.AppPending.Baseline

namespace Quic.AppPending.Baseline

open Quic.Baseline
open Quic.Expected.AppPending
open Quic.Expected.AppPending.Baseline

def datum (m : ByteMemory) (loc : Address × Nat) : Address :=
  if loc.2 = 1 then (m loc.1).zeroExtend 64 else read64 m loc.1

theorem publicReads {m m' : ByteMemory} {b r sp b' r' sp' : Address}
    {a a' : Arguments} {slots slots' : List Address}
    (same : publicInputs b r sp a m slots = publicInputs b' r' sp' a' m' slots') :
    ∀ loc ∈ ([(a.offset, 8), (a.selector, 8)] ++ stateReadPlan (publicInputs b r sp a m slots)),
      datum m loc = datum m' loc := by
  have argsEq : a = a' := congrArg Public.args same
  have slotsEq : slots = slots' := congrArg Public.indices same
  subst a' slots'
  let p := publicInputs b r sp a m slots
  let q := publicInputs b' r' sp' a m' slots
  have con : p.connectionAddress = q.connectionAddress := congrArg Public.connectionAddress same
  have tab : p.tableAddress = q.tableAddress := congrArg Public.tableAddress same
  have co : p.connection = q.connection := congrArg Public.connection same
  have perSlot (i : Address) (hi : i ∈ slots) :
      (⟨read64 m (slotAddress p.tableAddress i + 24), (stream m (slotAddress p.tableAddress i)).id,
        (stream m (slotAddress p.tableAddress i)).flags, m (slotAddress p.tableAddress i + 128),
        (stream m (slotAddress p.tableAddress i)).sent, (stream m (slotAddress p.tableAddress i)).written,
        (stream m (slotAddress p.tableAddress i)).limit⟩ : PublicSlot) =
      ⟨read64 m' (slotAddress p.tableAddress i + 24), (stream m' (slotAddress p.tableAddress i)).id,
        (stream m' (slotAddress p.tableAddress i)).flags, m' (slotAddress p.tableAddress i + 128),
        (stream m' (slotAddress p.tableAddress i)).sent, (stream m' (slotAddress p.tableAddress i)).written,
        (stream m' (slotAddress p.tableAddress i)).limit⟩ := by
    have all : p.slots = q.slots := congrArg Public.slots same
    change slots.map (fun j : Address => (⟨_, _, _, _, _, _, _⟩ : PublicSlot)) =
      slots.map (fun j : Address => (⟨_, _, _, _, _, _, _⟩ : PublicSlot)) at all
    have one := List.map_inj_left.mp all i hi
    change (⟨read64 m (slotAddress p.tableAddress i + 24), (stream m (slotAddress p.tableAddress i)).id,
        (stream m (slotAddress p.tableAddress i)).flags, m (slotAddress p.tableAddress i + 128),
        (stream m (slotAddress p.tableAddress i)).sent, (stream m (slotAddress p.tableAddress i)).written,
        (stream m (slotAddress p.tableAddress i)).limit⟩ : PublicSlot) =
      ⟨read64 m' (slotAddress q.tableAddress i + 24), (stream m' (slotAddress q.tableAddress i)).id,
        (stream m' (slotAddress q.tableAddress i)).flags, m' (slotAddress q.tableAddress i + 128),
        (stream m' (slotAddress q.tableAddress i)).sent, (stream m' (slotAddress q.tableAddress i)).written,
        (stream m' (slotAddress q.tableAddress i)).limit⟩ at one
    simpa only [← tab] using one
  intro loc member
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with (rfl | rfl) | inside
  · exact congrArg Public.connectionOffset same
  · exact congrArg Public.selector same
  · change loc ∈ stateReadPlan p at inside
    simp only [stateReadPlan, List.mem_append, List.mem_cons] at inside
    rcases inside with (rfl | conn) | indexed
    · exact congrArg Public.streamOffset same
    · obtain ⟨off, found, rfl⟩ := List.mem_map.mp conn
      simp only [List.mem_cons, List.not_mem_nil, or_false] at found
      rcases found with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp [datum, address]
      · exact (show read64 m (p.connectionAddress + 8#64) = read64 m' (q.connectionAddress + 8#64)
          from congrArg PublicConnection.state co).trans (by rw [← con])
      · exact (show read64 m (p.connectionAddress + 72#64) = read64 m' (q.connectionAddress + 72#64)
          from congrArg PublicConnection.pendingFlags co).trans (by rw [← con])
      · exact (show read64 m (p.connectionAddress + 224#64) = read64 m' (q.connectionAddress + 224#64)
          from congrArg PublicConnection.retire co).trans (by rw [← con])
      · exact (show read64 m (p.connectionAddress + 1336#64) = read64 m' (q.connectionAddress + 1336#64)
          from congrArg PublicConnection.applicationFlags co).trans (by rw [← con])
      · exact (show read64 m (p.connectionAddress + 2112#64) = read64 m' (q.connectionAddress + 2112#64)
          from congrArg PublicConnection.limit co).trans (by rw [← con])
      · exact (show read64 m (p.connectionAddress + 2120#64) = read64 m' (q.connectionAddress + 2120#64)
          from congrArg PublicConnection.sent co).trans (by rw [← con])
      · exact (show read64 m (p.connectionAddress + 2184#64) = read64 m' (q.connectionAddress + 2184#64)
          from congrArg Public.head same).trans (by rw [← con])
    · obtain ⟨i, hi, field⟩ := List.mem_flatMap.mp indexed
      change loc ∈ slotReadPlan (slotAddress p.tableAddress i) at field
      have equal := perSlot i hi
      simp only [slotReadPlan, List.mem_append, List.mem_singleton] at field
      rcases field with word | rfl
      · obtain ⟨off, which, rfl⟩ := List.mem_map.mp word
        simp only [List.mem_cons, List.not_mem_nil, or_false] at which
        rcases which with rfl | rfl | rfl | rfl | rfl | rfl
        · exact congrArg PublicSlot.next equal
        · exact congrArg PublicSlot.id equal
        · exact congrArg PublicSlot.flags equal
        · exact congrArg PublicSlot.written equal
        · exact congrArg PublicSlot.sent equal
        · exact congrArg PublicSlot.limit equal
      · exact congrArg (fun v => v.lostCount.zeroExtend 64) equal

theorem assemble {profile : Quic.Put24.Contract.Profile} (m : Model profile)
    (total : ∀ l a slots s, m.entry l a slots s → ∃ es t, m.run l s es t)
    (result : Across m fun l a slots s es t =>
      es.length ≤ stepBound profile slots.length ∧ m.abi l s t ∧
        OutcomeAgrees m a slots s t ∧ Frame m a s t ∧ m.effects s t)
    (scope : Across m fun l a slots s es _ => ∀ x ∈ es, Allowed profile (m.key l a slots s) x)
    (independent : PriorIndependent m) (paired : TracePublic m) :
    Quic.Baseline.Equal (requirements m) := by
  have loading : Quic.Put24.Contract.LoadPreserved profile := by
    intro l
    rw [l.callIdentity, l.entryIdentity, ← l.linkedTarget]
    bv_omega
  have status : Across m fun _ _ _ _ _ t => m.status t = 0 := by
    intro l a slots s es t e run
    exact (result l a slots s es t e run).2.2.1.1
  have capacity : Across m fun _ _ _ _ _ t => m.status t ≠ 1 := by
    intro l a slots s es t e run
    rw [status l a slots s es t e run]
    decide
  have output : Across m fun _ a slots s _ t => OutcomeAgrees m a slots s t := by
    intro l a slots s es t e run
    exact (result l a slots s es t e run).2.2.1
  have rollback : Across m fun _ a _ s _ t => m.status t ≠ 0 →
      ∀ addr, a.stateRegion.Contains addr → m.bytes t addr = m.bytes s addr := by
    intro l a slots s es t e run failed
    exact (failed (status l a slots s es t e run)).elim
  have footprint : Across m fun l a slots s es t =>
      Frame m a s t ∧ ∀ x ∈ es, Allowed profile (m.key l a slots s) x := by
    intro l a slots s es t e run
    exact ⟨(result l a slots s es t e run).2.2.2.1, scope l a slots s es t e run⟩
  have abi : Across m fun l _ _ s _ t => m.abi l s t := by
    intro l a slots s es t e run
    exact (result l a slots s es t e run).2.1
  have execution : (∀ l a slots s, m.entry l a slots s → ∃ es t, m.run l s es t) ∧
      Across m fun _ _ slots _ es _ => es.length ≤ stepBound profile slots.length := by
    refine ⟨total, ?_⟩
    intro l a slots s es t e run
    exact (result l a slots s es t e run).1
  have disclosure : Across m fun _ a slots s _ t => OutcomeAgrees m a slots s t ∧ Frame m a s t := by
    intro l a slots s es t e run
    exact ⟨output l a slots s es t e run, (result l a slots s es t e run).2.2.2.1⟩
  have timing : TimingPublic m := by
    intro charge l a slots s es t l' a' slots' s' es' t' e e' run run' same
    rw [paired l a slots s es t l' a' slots' s' es' t' e e' run run' same]
  have effects : Across m fun _ _ _ s _ t => m.effects s t := by
    intro l a slots s es t e run
    exact (result l a slots s es t e run).2.2.2.2
  exact ⟨status, capacity, output, independent, rollback, output, footprint,
    ⟨footprint, effects⟩, ⟨execution, effects⟩, effects, effects, effects, effects, effects,
    ⟨loading, abi⟩, ⟨footprint, effects⟩, effects, execution, ⟨execution, effects⟩,
    disclosure, paired, paired, timing, disclosure, timing, effects, ⟨rollback, effects⟩,
    effects, effects⟩

end Quic.AppPending.Baseline

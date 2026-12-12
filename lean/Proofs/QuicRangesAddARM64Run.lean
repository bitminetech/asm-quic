import Proofs.QuicRangesAddARM64FullAck
import Proofs.QuicRangesAddARM64Insert
import Proofs.QuicRangesAddARM64Invalid
import Proofs.QuicRangesAddARM64Loss
import Proofs.QuicRangesAddARM64Overlap

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)

set_option maxHeartbeats 2000000 in
/-- The linked ARM64 leaf has a fetched execution with the reference status, bytes and ABI
for every admitted request on the three registered platforms. -/
theorem read_execution (os : OS) (load : Load os.profile) (s : State)
    (entered : ReadEntered os load s) :
    ∃ t trace, LocatedRuns os load s trace t ∧ trace.length ≤ (registered os).bound ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  let request := requestAt (memoryBytes s.mem) (reg s 1).toNat
  let count := RangesRemove.count (memoryBytes s.mem) (reg s 0).toNat
  let rows := active (memoryBytes s.mem) (reg s 0).toNat
  by_cases invalid : ¬ RangesRemove.supportedCapacity request.capacity ∨
      request.capacity < count ∨ request.incoming.stop < request.incoming.start
  · obtain ⟨t, trace, run, bound, complete, abi, status, bytes⟩ := registered_invalid os load s entered invalid
    exact ⟨t, trace, run, Nat.le_trans bound (show 14 ≤ 256 by decide), complete, abi, status, bytes⟩
  have capacity : RangesRemove.supportedCapacity request.capacity := by
    exact Classical.byContradiction (fun unsupported => invalid (.inl unsupported))
  have fits : count ≤ request.capacity := Nat.le_of_not_gt (fun excess => invalid (.inr (.inl excess)))
  have ordered : ¬ request.incoming.stop < request.incoming.start := fun reverse => invalid (.inr (.inr reverse))
  have orderedRows : wellFormed rows := entered.2.activeOrder capacity fits
  obtain ⟨front, middle, tail, split, splice, earlier, touching, next, after⟩ :=
    exactSplice_window rows request.incoming orderedRows
  cases middle with
  | cons first rest =>
    have hit : let splice := exactSplice rows request.incoming; splice.first < splice.past := by
      dsimp only
      rw [splice]
      simp
    exact registered_exact_overlap os load s entered capacity fits ordered hit
  | nil =>
    have joined : rows = front ++ tail := by simpa only [List.append_nil] using split
    let index := front.length
    have prefixRows : rows.take index = front := by rw [joined]; simp [index]
    have tailRows : rows.drop index = tail := by rw [joined]; exact List.drop_left
    have indexBound : index ≤ count := by
      have len : rows.length = count := active_length _ _
      rw [joined, List.length_append] at len
      dsimp only [index]
      omega
    have precedes : ∀ r ∈ rows.take index, r.stop < request.incoming.start := by
      rw [prefixRows]
      exact earlier
    have gap : ∀ r, (rows.drop index).head? = some r →
        ¬ r.stop < request.incoming.start ∧ request.incoming.stop < r.start := by
      intro r hr
      rw [tailRows] at hr
      have valid : request.incoming.start ≤ r.stop := next r (by simpa only [List.nil_append] using hr)
      have h := after r (List.mem_of_getElem? ((List.head?_eq_getElem? (l := tail)).symm.trans hr))
      exact ⟨Nat.not_lt_of_ge valid, h⟩
    by_cases room : count < request.capacity
    · obtain ⟨t, trace, run, bound, complete, abi, status, bytes⟩ :=
        registered_insert os load s index entered capacity room ordered indexBound precedes gap
      exact ⟨t, trace, run, Nat.le_trans bound (show 73 ≤ 256 by decide), complete, abi, status, bytes⟩
    have full : count = request.capacity := Nat.le_antisymm fits (Nat.le_of_not_gt room)
    change request.capacity = 4 ∨ request.capacity = 6 at capacity
    rcases capacity with loss | ack
    · have fullLoss := full.trans loss
      have indexFits : index ≤ 4 := by rwa [fullLoss] at indexBound
      obtain ⟨t, trace, run, bound, complete, abi, status, bytes⟩ :=
        registered_full_loss os load s index entered fullLoss loss ordered indexFits precedes gap
      exact ⟨t, trace, run, Nat.le_trans bound (show 114 ≤ 256 by decide), complete, abi, status, bytes⟩
    · have fullAck := full.trans ack
      have indexFits : index ≤ 6 := by rwa [fullAck] at indexBound
      obtain ⟨t, trace, run, bound, complete, abi, status, bytes⟩ :=
        registered_full_ack os load s index entered fullAck ack ordered indexFits precedes gap
      exact ⟨t, trace, run, Nat.le_trans bound (show 70 ≤ 256 by decide), complete, abi, status, bytes⟩

theorem registered_execution (os : OS) (load : Load os.profile) (s : State)
    (entered : Entered (registered os) load s) :
    ∃ t trace, LocatedRuns os load s trace t ∧ trace.length ≤ (registered os).bound ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 :=
  read_execution os load s (read_entered os load s entered)

theorem registered_terminal (os : OS) (load : Load os.profile) (entry s : State)
    (done : (registered os).complete load entry s) (o : Obs) (t : State) :
    ¬ (registered os).step load entry s o t := fun step => step.1 done

theorem registered_completed (os : OS) :
    Completed (registered os) fun load s _ t =>
      (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  intro load s trace t entered candidate done
  obtain ⟨final, canonical, run, _, finish, abi, exactStatus, exactBytes⟩ :=
    registered_execution os load s entered
  have same := (complete_unique
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) (located_runs run) finish candidate done).2
  exact same ▸ ⟨abi, exactStatus, exactBytes⟩

theorem registered_terminates (os : OS) : Terminates (registered os) := by
  constructor
  · intro load s entered
    obtain ⟨t, trace, run, _, finish, _⟩ := registered_execution os load s entered
    exact ⟨trace, t, located_runs run, finish⟩
  · intro load s trace t entered candidate
    obtain ⟨final, canonical, run, bound, finish, _⟩ := registered_execution os load s entered
    obtain ⟨tail, eq, _⟩ := prefix_of_complete
      (step := (registered os).step load s) (done := (registered os).complete load s)
      transition_deterministic (registered_terminal os load s) (located_runs run) finish candidate
    rw [eq, List.length_append] at bound
    omega

theorem registered_no_effects (os : OS) :
    AllRuns (registered os) fun _ _ trace _ => trace.flatMap Obs.effects = [] := by
  intro load s trace t entered run
  clear entered
  change Chain (transition load.actualEntry (layout load s).continuation) s trace t at run
  induction run with
  | nil => rfl
  | next head _ ih =>
    obtain ⟨_, _, _, _, observed, _⟩ := head
    simp [observed, observe, ih]

private theorem located_fetches {base cont : Word} {s t : State} {trace : List Obs}
    (run : Chain (locatedTransition base cont) s trace t) :
    ∀ o ∈ trace, ∃ offset : Nat, offset + 4 ≤ image.length ∧
      o.fetch = ⟨.fetch, base + BitVec.ofNat 64 offset, 4⟩ := by
  induction run with
  | nil => simp
  | next head _ ih =>
    intro o seen
    rcases List.mem_cons.mp seen with found | found
    · subst o
      exact head.2.1
    · exact ih o found

/-- Every fetched observation, including all partial executions, lies within the code loan. -/
theorem registered_fetch_safe (os : OS) :
    AllRuns (registered os) fun load s trace _ =>
      ∀ o ∈ trace, safe os.profile image (memoryBytes s.mem) (layout load s) o.fetch := by
  intro load s trace t entered candidate o seen
  obtain ⟨final, canonical, run, _, finish, _⟩ := registered_execution os load s entered
  obtain ⟨tail, eq, _⟩ := prefix_of_complete
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) (located_runs run) finish candidate
  have occurs : o ∈ canonical := by rw [eq]; exact List.mem_append_left tail seen
  obtain ⟨offset, inside, event⟩ := located_fetches run o occurs
  have codeValid : load.actualEntry.toNat + image.length ≤ 2^64 := entered.2.code
  have offsetSmall : offset < 2^64 := by omega
  have addrSmall : load.actualEntry.toNat + offset < 2^64 := by omega
  have address : (load.actualEntry + BitVec.ofNat 64 offset).toNat =
      load.actualEntry.toNat + offset := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetSmall,
      Nat.mod_eq_of_lt addrSmall]
  rw [event]
  change 0 < 4 ∧ load.actualEntry.toNat ≤ (load.actualEntry + BitVec.ofNat 64 offset).toNat ∧
    (load.actualEntry + BitVec.ofNat 64 offset).toNat + 4 ≤ load.actualEntry.toNat + image.length
  rw [address]
  omega

/-- No admitted execution prefix can enter the exception or stopped states. -/
theorem registered_no_fault (os : OS) :
    AllRuns (registered os) fun _ _ _ t => t.status = .Running := by
  intro load s trace t entered candidate
  obtain ⟨final, canonical, run, _, finish, finalABI, _, _⟩ := registered_execution os load s entered
  obtain ⟨_, _, suffix⟩ := prefix_of_complete
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) (located_runs run) finish candidate
  cases suffix with
  | nil => exact finalABI.2.2.1
  | next step _ => exact step.2.1

end Quic.RangesAdd.ARM64

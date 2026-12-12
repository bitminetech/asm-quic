import Proofs.QuicRangesAddX86Loss
import Proofs.QuicRangesAddX86FullAck
import Proofs.QuicRangesAddDeterministic

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)

set_option maxHeartbeats 2000000 in
/-- The linked x86-64 leaf has a fetched execution with the reference status, bytes and ABI
for every admitted request on the three registered platforms. -/
theorem registered_execution (os : OS) (load : Load os.profile) (s : Cpu)
    (entered : Entered (registered os) load s) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ (registered os).bound ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  let request := requestAt (memoryBytes s.mem) s.regs.rsi.toNat
  let count := RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat
  let rows := active (memoryBytes s.mem) s.regs.rdi.toNat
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
      exact ⟨t, trace, run, Nat.le_trans bound (show 80 ≤ 256 by decide), complete, abi, status, bytes⟩
    have full : count = request.capacity := Nat.le_antisymm fits (Nat.le_of_not_gt room)
    change request.capacity = 4 ∨ request.capacity = 6 at capacity
    rcases capacity with loss | ack
    · have fullLoss := full.trans loss
      have indexFits : index ≤ 4 := by rwa [fullLoss] at indexBound
      obtain ⟨t, trace, run, bound, complete, abi, status, bytes⟩ :=
        registered_full_loss os load s index entered fullLoss loss ordered indexFits precedes gap
      exact ⟨t, trace, run, bound, complete, abi, status, bytes⟩
    · have fullAck := full.trans ack
      have indexFits : index ≤ 6 := by rwa [fullAck] at indexBound
      obtain ⟨t, trace, run, bound, complete, abi, status, bytes⟩ :=
        registered_full_ack os load s index entered fullAck ack ordered indexFits precedes gap
      exact ⟨t, trace, run, Nat.le_trans bound (show 65 ≤ 256 by decide), complete, abi, status, bytes⟩

theorem registered_terminal (os : OS) (load : Load os.profile) (entry s : Cpu)
    (done : (registered os).complete load entry s) (o : Obs) (t : Cpu) :
    ¬ (registered os).step load entry s o t := transition_terminal done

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
    transition_deterministic (registered_terminal os load s) run finish candidate done).2
  exact same ▸ ⟨abi, exactStatus, exactBytes⟩

theorem registered_terminates (os : OS) : Terminates (registered os) := by
  constructor
  · intro load s entered
    obtain ⟨t, trace, run, _, finish, _⟩ := registered_execution os load s entered
    exact ⟨trace, t, run, finish⟩
  · intro load s trace t entered candidate
    obtain ⟨final, canonical, run, bound, finish, _⟩ := registered_execution os load s entered
    obtain ⟨tail, eq, _⟩ := prefix_of_complete
      (step := (registered os).step load s) (done := (registered os).complete load s)
      transition_deterministic (registered_terminal os load s) run finish candidate
    rw [eq, List.length_append] at bound
    omega

end Quic.RangesAdd.X86_64

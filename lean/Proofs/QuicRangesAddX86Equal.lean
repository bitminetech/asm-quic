import Proofs.QuicRangesAddX86TailSafety
import Proofs.QuicRangesAddX86InvalidTrace
import Proofs.QuicRangesAddBaseline

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs)

attribute [local irreducible] memoryBytes listBytes

/-- The linked observation sequence is computed from the public request and active intervals. -/
noncomputable def canonicalTrace (m : ByteMemory) (l : Layout) : List Obs := by
  classical
  exact
  let req := requestAt m l.request.toNat
  let count := RangesRemove.count m l.list.toNat
  let cap := BitVec.ofNat 64 req.capacity
  if InvalidPublic m l then invalidTrace l.code l.list l.request l.stack cap count
  else
    let splice := exactSplice (active m l.list.toNat) req.incoming
    if splice.first < splice.past then exactOverlapTrace l cap splice.first splice.past count
    else if count < req.capacity then
      scannedTrace l.code l.list l.request cap splice.first count ++ insertFinalTrace l splice.first count
    else if req.capacity = 4 then fullLossTrace l splice.first
    else scannedTrace l.code l.list l.request 6 splice.first count ++ fullAckTailTrace l.code l.stack

set_option maxHeartbeats 2000000 in
/-- The linked x86-64 leaf has a fetched execution with the reference status, bytes and ABI
for every admitted request on the three registered platforms. -/
theorem registered_canonical (os : OS) (load : Load os.profile) (s : Cpu)
    (entered : Entered (registered os) load s) :
    let l := layout load s
    let m := memoryBytes s.mem
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ (registered os).bound ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 ∧
      trace = canonicalTrace m l ∧ DataSafe os l m trace := by
  let l := layout load s
  let m := memoryBytes s.mem
  let request := requestAt (memoryBytes s.mem) s.regs.rsi.toNat
  let count := RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat
  let rows := active (memoryBytes s.mem) s.regs.rdi.toNat
  by_cases invalid : ¬ RangesRemove.supportedCapacity request.capacity ∨
      request.capacity < count ∨ request.incoming.stop < request.incoming.start
  · obtain ⟨t, trace, run, bound, shape, complete, abi, status, bytes⟩ := registered_invalid os load s entered invalid
    refine ⟨t, trace, run, Nat.le_trans bound (show 14 ≤ 256 by decide), complete, abi, status, bytes, ?_, ?_⟩
    · have bad : InvalidPublic (memoryBytes s.mem) (layout load s) := invalid
      simp only [canonicalTrace, if_pos bad]
      exact shape
    · rw [shape]
      exact invalid_trace_data os l m _ _ entered.2
  have capacity : RangesRemove.supportedCapacity request.capacity := by
    exact Classical.byContradiction (fun unsupported => invalid (.inl unsupported))
  have fits : count ≤ request.capacity := Nat.le_of_not_gt (fun excess => invalid (.inr (.inl excess)))
  have ordered : ¬ request.incoming.stop < request.incoming.start := fun reverse => invalid (.inr (.inr reverse))
  have valid : ¬ InvalidPublic (memoryBytes s.mem) (layout load s) := invalid
  have orderedRows : wellFormed rows := entered.2.activeOrder capacity fits
  obtain ⟨front, middle, tail, split, splice, earlier, touching, next, after⟩ :=
    exactSplice_window rows request.incoming orderedRows
  cases middle with
  | cons first rest =>
    have hit : let splice := exactSplice rows request.incoming; splice.first < splice.past := by
      dsimp only
      rw [splice]
      simp
    obtain ⟨t, trace, run, len, shape, done, abi, status, bytes⟩ :=
      registered_exact_overlap os load s entered capacity fits ordered hit
    refine ⟨t, trace, run, len, done, abi, status, bytes, ?_, ?_⟩
    · rw [canonicalTrace, if_neg valid]
      simp only [layout]
      dsimp only [rows, request] at hit
      rw [if_pos hit]
      exact shape
    · rw [shape]
      have past : (exactSplice rows request.incoming).past ≤ count := by
        have lengths : rows.length = count := active_length _ _
        rw [split, List.length_append, List.length_append] at lengths
        rw [splice]
        simp only [List.length_cons] at lengths ⊢
        omega
      exact exact_overlap_data os l m _ _ _ count capacity fits rfl hit past entered.2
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
    have first : (exactSplice rows request.incoming).first = index := by rw [splice]
    have empty : ¬ (exactSplice rows request.incoming).first < (exactSplice rows request.incoming).past := by
      rw [splice]
      simp
    by_cases room : count < request.capacity
    · obtain ⟨t, trace, run, bound, complete, abi, status, bytes, shape⟩ :=
        registered_insert os load s index entered capacity room ordered indexBound precedes gap
      refine ⟨t, trace, run, Nat.le_trans bound (show 80 ≤ 256 by decide), complete, abi, status, bytes, ?_, ?_⟩
      · rw [canonicalTrace, if_neg valid]
        simp only [layout]
        dsimp only [rows, request, count] at empty room first
        rw [if_neg empty, if_pos room, first]
        exact shape
      · rw [shape]
        exact dataSafe_append (scanned_data os l m _ index count capacity fits rfl indexBound entered.2)
          (insert_final_data os l m index count capacity room rfl indexBound entered.2)
    have full : count = request.capacity := Nat.le_antisymm fits (Nat.le_of_not_gt room)
    change request.capacity = 4 ∨ request.capacity = 6 at capacity
    rcases capacity with loss | ack
    · have fullLoss := full.trans loss
      have indexFits : index ≤ 4 := by rwa [fullLoss] at indexBound
      obtain ⟨t, trace, run, bound, shape, complete, abi, status, bytes⟩ :=
        registered_full_loss os load s index entered fullLoss loss ordered indexFits precedes gap
      refine ⟨t, trace, run, bound, complete, abi, status, bytes, ?_, ?_⟩
      · rw [canonicalTrace, if_neg valid]
        simp only [layout]
        dsimp only [rows, request, count] at empty room first loss
        rw [if_neg empty, if_neg room, if_pos loss, first]
        exact shape
      · rw [shape]
        exact full_loss_data os l m index loss fullLoss indexFits entered.2
    · have fullAck := full.trans ack
      have indexFits : index ≤ 6 := by rwa [fullAck] at indexBound
      obtain ⟨t, trace, run, bound, shape, complete, abi, status, bytes⟩ :=
        registered_full_ack os load s index entered fullAck ack ordered indexFits precedes gap
      refine ⟨t, trace, run, Nat.le_trans bound (show 65 ≤ 256 by decide), complete, abi, status, bytes, ?_, ?_⟩
      · have notLoss : request.capacity ≠ 4 := by rw [ack]; decide
        rw [canonicalTrace, if_neg valid]
        simp only [layout]
        dsimp only [rows, request, count] at empty room first notLoss fullAck
        rw [if_neg empty, if_neg room, if_neg notLoss, first, fullAck]
        exact shape
      · rw [shape]
        exact dataSafe_append (scanned_data os l m 6 index 6 (.inr ack) fits fullAck indexFits entered.2)
          (full_ack_data os l m entered.2)

theorem canonical_public (m n : ByteMemory) (l : Layout) (key : PublicInputs m n l) :
    canonicalTrace m l = canonicalTrace n l := by
  by_cases bad : InvalidPublic m l
  · have otherBad : InvalidPublic n l := by
      unfold InvalidPublic at bad ⊢
      dsimp only at bad ⊢
      rwa [key.1, ← key.2.1]
    rw [canonicalTrace, canonicalTrace, if_pos bad, if_pos otherBad]
    rw [key.1, key.2.1]
  · have otherGood : ¬ InvalidPublic n l := by
      unfold InvalidPublic at bad ⊢
      dsimp only at bad ⊢
      rwa [key.1, ← key.2.1]
    have supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity := by
      exact Classical.byContradiction (fun h => bad (.inl h))
    have fits : RangesRemove.count m l.list.toNat ≤ (requestAt m l.request.toNat).capacity :=
      Nat.le_of_not_gt (fun h => bad (.inr (.inl h)))
    rw [canonicalTrace, canonicalTrace, if_neg bad, if_neg otherGood]
    rw [key.1, key.2.1, key.2.2 supported fits]

/-- Public-equal entries execute the same instructions and observe the same addresses. -/
theorem registered_paired (os : OS) :
    Paired (registered os) fun _ _ a _ _ b _ => a = b := by
  intro load other s d a b t u entered entered' same key run run' done done'
  change layout load s = layout other d at same
  change PublicInputs (memoryBytes s.mem) (memoryBytes d.mem) (layout load s) at key
  obtain ⟨x, p, pRun, _, pDone, _, _, _, pShape, _⟩ := registered_canonical os load s entered
  obtain ⟨y, q, qRun, _, qDone, _, _, _, qShape, _⟩ := registered_canonical os other d entered'
  have aEq := (complete_unique (step := (registered os).step load s)
    (done := (registered os).complete load s) transition_deterministic (registered_terminal os load s)
    run done pRun pDone).1
  have bEq := (complete_unique (step := (registered os).step other d)
    (done := (registered os).complete other d) transition_deterministic (registered_terminal os other d)
    run' done' qRun qDone).1
  rw [aEq, bEq, pShape, qShape, ← same]
  exact canonical_public _ _ _ key

theorem registered_equal (os : OS) : Equal (requirements (registered os)) := by
  refine baseline_of_canonical (registered os) (fun _ _ => transition_deterministic)
    (registered_terminal os) ?_ (registered_paired os)
  intro load s entered
  obtain ⟨t, trace, run, bound, done, abi, status, bytes, _, data⟩ := registered_canonical os load s entered
  refine ⟨trace, t, run, done, bound, status, bytes, abi, ?_, registered_no_effects os load s trace t entered run⟩
  intro o h
  exact ⟨registered_fetch_safe os load s trace t entered run o h, fun e he => (data o h e he).1⟩

theorem linux_equal : LinuxExpected := registered_equal .linux
theorem windows_equal : WindowsExpected := registered_equal .windows
theorem macos_equal : MacosExpected := registered_equal .macos

end Quic.RangesAdd.X86_64

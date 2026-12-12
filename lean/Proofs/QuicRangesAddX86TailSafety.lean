import Proofs.QuicRangesAddX86Loss

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.CrxTouches.Registered (Obs)

attribute [local irreducible] memoryBytes listBytes

private theorem slot_len (l : Layout) (m : ByteMemory) (i : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (inside : i < (requestAt m l.request.toNat).capacity) : 8+16*i+16 ≤ listBytes m l := by
  unfold listBytes
  dsimp only
  rw [if_pos (show (requestAt m l.request.toNat).capacity = 4 ∨ _ from supported)]
  unfold RangesRemove.listSize
  omega

private theorem slot_read (os : OS) (l : Layout) (m : ByteMemory) (i part : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (fits : RangesRemove.count m l.list.toNat ≤ (requestAt m l.request.toNat).capacity)
    (valid : (listLoan m l).Valid) (inside : i < RangesRemove.count m l.list.toNat)
    (partFits : part+8 ≤ 16) :
    DataAccess os l m ⟨.read, slotPtr l.list i + BitVec.ofNat 64 part, 8⟩ := by
  rw [slotPtr_add]
  exact read_slot os l m i part supported fits valid inside (by omega)

private theorem slot_write (os : OS) (l : Layout) (m : ByteMemory) (i part : Nat)
    (valid : (listLoan m l).Valid) (size : 8+16*i+16 ≤ listBytes m l)
    (partFits : part+8 ≤ 16) :
    DataAccess os l m ⟨.write, slotPtr l.list i + BitVec.ofNat 64 part, 8⟩ := by
  rw [slotPtr_add]
  exact write_list os l m _ 8 valid (by decide) (by omega)

private theorem shift_data (os : OS) (l : Layout) (m : ByteMemory) (index n : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (room : RangesRemove.count m l.list.toNat < (requestAt m l.request.toNat).capacity)
    (valid : (listLoan m l).Valid) (inside : index+n ≤ RangesRemove.count m l.list.toNat) :
    DataSafe os l m (shiftTrace l.code l.list (8+16*index) n) := by
  induction n with
  | zero => exact dataSafe_nil _ _ _
  | succ n ih =>
    rw [shiftTrace]
    refine dataSafe_append ?_ (ih (by omega))
    intro o h e data
    have dest : l.list + BitVec.ofNat 64 (8+16*index+16*(n+1)) = slotPtr l.list (index+n+1) := by
      rw [show 8+16*index+16*(n+1) = 8+16*(index+n+1) by omega, BitVec.ofNat_add]
      exact (BitVec.add_assoc _ _ _).symm
    have previous := slotPtr_next l.list (index+n)
    have low : slotPtr l.list (index+n+1) + 18446744073709551600#64 = slotPtr l.list (index+n) := by
      rw [← previous]
      bv_omega
    have high : slotPtr l.list (index+n+1) + 18446744073709551608#64 = slotPtr l.list (index+n)+8 := by
      rw [← previous]
      bv_omega
    rw [dest] at h
    simp [insertMoveTrace, insertDoneTrace, siteObservation] at h
    rcases h with h|h|h|h|h|h|h|h <;> subst o <;> simp at data <;> subst e
    · rw [low]
      simpa using slot_read os l m (index+n) 0 supported (by omega) valid (by omega) (by decide)
    · rw [high]
      exact slot_read os l m (index+n) 8 supported (by omega) valid (by omega) (by decide)
    · simpa using slot_write os l m (index+n+1) 0 valid (slot_len l m _ supported (by omega)) (by decide)
    · exact slot_write os l m (index+n+1) 8 valid (slot_len l m _ supported (by omega)) (by decide)

theorem insert_final_data (os : OS) (l : Layout) (m : ByteMemory) (index count : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (room : count < (requestAt m l.request.toNat).capacity)
    (exactCount : RangesRemove.count m l.list.toNat = count) (inside : index ≤ count)
    (loans : Loans os.profile image m l) :
    DataSafe os l m (insertFinalTrace l index count) := by
  unfold insertFinalTrace
  refine dataSafe_append (dataSafe_append (dataSafe_append ?_ ?_) ?_) ?_
  · intro o h e data
    simp [insertSetupTrace, siteObservation] at h
    rcases h with h|h|h|h <;> subst o <;> simp at data
  · exact shift_data os l m index (count-index) supported (by omega) loans.list (by omega)
  · intro o h e data
    simp [insertDoneTrace, siteObservation] at h
    rcases h with h|h <;> subst o <;> simp at data
  · rw [← slotPtr_address]
    exact success_data os l m index loans.list (slot_len l m _ supported (by omega)) loans.stack

theorem full_ack_data (os : OS) (l : Layout) (m : ByteMemory)
    (loans : Loans os.profile image m l) : DataSafe os l m (fullAckTailTrace l.code l.stack) := by
  intro o h e data
  simp [fullAckTailTrace, returnTrace, siteObservation] at h
  rcases h with h|h|h|h|h|h <;> subst o <;> simp at data
  subst e
  exact read_stack os l m loans.stack

private theorem compact_test_data (os : OS) (l : Layout) (m : ByteMemory) (done pin : Bool) :
    DataSafe os l m (compactTestTrace l.code done pin) := by
  intro o h e data
  cases done <;> cases pin <;> simp [compactTestTrace, siteObservation] at h
  all_goals rcases h with h|h|h|h|h <;> (first | subst o; simp at data | contradiction)

private theorem compact_loop_data (os : OS) (l : Layout) (m : ByteMemory) (dst src n : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (fits : RangesRemove.count m l.list.toNat ≤ (requestAt m l.request.toNat).capacity)
    (valid : (listLoan m l).Valid) (inside : dst+n ≤ RangesRemove.count m l.list.toNat) :
    DataSafe os l m (compactLoopTrace l.code l.list n dst src) := by
  induction n generalizing dst src with
  | zero => exact compact_test_data os l m _ _
  | succ n ih =>
    rw [compactLoopTrace]
    dsimp only
    refine dataSafe_append (dataSafe_append (compact_test_data os l m _ _) ?_) (ih _ _ (by omega))
    rw [← slotPtr_address, ← slotPtr_address]
    intro o h e data
    simp [compactMoveTrace, siteObservation] at h
    rcases h with h|h|h|h|h|h|h <;> subst o <;> simp at data <;> subst e
    · simpa using slot_read os l m (min src (dst+n+1-1)) 0 supported fits valid (by omega) (by decide)
    · simpa using slot_write os l m dst 0 valid (slot_len l m _ supported (by omega)) (by decide)
    · exact slot_read os l m (min src (dst+n+1-1)) 8 supported fits valid (by omega) (by decide)
    · exact slot_write os l m dst 8 valid (slot_len l m _ supported (by omega)) (by decide)

private theorem compact_final_data (os : OS) (l : Layout) (m : ByteMemory) (first past count : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (fits : count ≤ (requestAt m l.request.toNat).capacity)
    (exactCount : RangesRemove.count m l.list.toNat = count) (inside : first < count)
    (loans : Loans os.profile image m l) :
    DataSafe os l m (compactFinalTrace l.code l.list l.stack first past count) := by
  unfold compactFinalTrace compactSetupTrace
  refine dataSafe_append (dataSafe_append ?_ ?_) ?_
  · intro o h e data
    simp [compactEntryTrace, siteObservation] at h
    rcases h with h|h|h <;> subst o <;> simp at data
  · split
    · exact dataSafe_nil _ _ _
    · exact compact_loop_data os l m _ _ _ supported (by omega) loans.list (by omega)
  · rw [← slotPtr_address]
    exact success_data os l m first loans.list (slot_len l m _ supported (by omega)) loans.stack

private theorem overlap_dispatch_data (os : OS) (l : Layout) (m : ByteMemory) (i : Nat)
    (exhausted : Bool)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (fits : RangesRemove.count m l.list.toNat ≤ (requestAt m l.request.toNat).capacity)
    (valid : (listLoan m l).Valid)
    (inside : exhausted = false → i < RangesRemove.count m l.list.toNat) :
    DataSafe os l m (overlapDispatchTrace l.code (slotPtr l.list i) exhausted) := by
  intro o h e data
  cases exhausted <;> simp [overlapDispatchTrace, siteObservation] at h
  · rcases h with h|h|h|h <;> subst o <;> simp at data
    subst e
    simpa using slot_read os l m i 0 supported fits valid (inside rfl) (by decide)
  · rcases h with h|h <;> subst o <;> simp at data

private theorem overlap_prefix_data (os : OS) (l : Layout) (m : ByteMemory) (i n : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (fits : RangesRemove.count m l.list.toNat ≤ (requestAt m l.request.toNat).capacity)
    (valid : (listLoan m l).Valid)
    (inside : i+n ≤ RangesRemove.count m l.list.toNat) :
    DataSafe os l m (overlapPrefixTrace l.code n (slotPtr l.list i)) := by
  induction n generalizing i with
  | zero => exact dataSafe_nil _ _ _
  | succ n ih =>
    rw [overlapPrefixTrace, slotPtr_next]
    refine dataSafe_append (dataSafe_append
      (overlap_dispatch_data os l m i false supported fits valid (by omega)) ?_) (ih (i+1) (by omega))
    intro o h e data
    simp [overlapNextTrace, siteObservation] at h
    rcases h with h|h|h|h|h|h <;> subst o <;> simp at data
    subst e
    exact slot_read os l m i 8 supported fits valid (by omega) (by decide)

theorem exact_overlap_data (os : OS) (l : Layout) (m : ByteMemory) (cap : Val) (i past count : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity)
    (fits : count ≤ (requestAt m l.request.toNat).capacity)
    (exactCount : RangesRemove.count m l.list.toNat = count) (hit : i < past) (inside : past ≤ count)
    (loans : Loans os.profile image m l) :
    DataSafe os l m (exactOverlapTrace l cap i past count) := by
  unfold exactOverlapTrace
  refine dataSafe_append (dataSafe_append (dataSafe_append (dataSafe_append
    (scanned_data os l m cap i count supported (by omega) exactCount (by omega) loans) ?_) ?_) ?_) ?_
  · intro o h e data
    simp [overlapSetupTrace, siteObservation] at h
    rcases h with h|h|h|h|h|h <;> subst o <;> simp at data
    subst e
    exact slot_read os l m i 8 supported (by omega) loans.list (by omega) (by decide)
  · exact overlap_prefix_data os l m _ _ supported (by omega) loans.list (by omega)
  · apply overlap_dispatch_data os l m past _ supported (by omega) loans.list
    intro notEnd
    have distinct : past ≠ count := by simpa using notEnd
    omega
  · exact compact_final_data os l m i past count supported fits exactCount (by omega) loans

set_option maxHeartbeats 1000000 in
theorem full_loss_data (os : OS) (l : Layout) (m : ByteMemory) (i : Nat)
    (cap : (requestAt m l.request.toNat).capacity = 4)
    (exactCount : RangesRemove.count m l.list.toNat = 4) (inside : i ≤ 4)
    (loans : Loans os.profile image m l) :
    DataSafe os l m (fullLossTrace l i) := by
  have supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity := Or.inl cap
  unfold fullLossTrace
  refine dataSafe_append (dataSafe_append (dataSafe_append
    (scanned_data os l m 4 i 4 supported (by omega) exactCount inside loans) ?_) ?_)
    (compact_final_data os l m (min i 3) 4 4 supported (by omega) exactCount (by omega) loans)
  · intro o h e data
    unfold lossPositionTrace at h
    generalize decide (i=4) = b at h
    cases b <;> simp [siteObservation] at h
    · rcases h with h|h|h|h|h|h <;> subst o <;> simp at data
    · rcases h with h|h|h|h|h|h|h <;> subst o <;> simp at data
  · intro o h e data
    simp [lossWidenTrace, siteObservation] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h <;> subst o <;> simp at data <;> subst e
    · have addr : l.list + 72#64 - 16#64 = slotPtr l.list 3 := by
        dsimp [slotPtr]
        bv_omega
      rw [addr]
      simpa using slot_read os l m 3 0 supported (by omega) loans.list (by omega) (by decide)
    · have addr : l.list + 72#64 - 8#64 = slotPtr l.list 3 + 8#64 := by
        dsimp [slotPtr]
        bv_omega
      rw [addr]
      exact slot_read os l m 3 8 supported (by omega) loans.list (by omega) (by decide)

end Quic.RangesAdd.X86_64

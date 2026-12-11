import Reference.QuicConnNewHistory

namespace Quic.ConnNew

theorem descriptor_layout (units : Nat) (positive : 0 < units) :
    recordCapacity (128 * units) = units - 1 ∧
    descriptorOffset (128 * units) = 128 * units - 112 ∧
    descriptorOffset (128 * units) + historyDescriptorBytes ≤ 128 * units := by
  unfold descriptorOffset recordCapacity buddyHeaderBytes sentRecordBytes historyDescriptorBytes
  omega

theorem buddy_descriptor_layout (order : Nat) (large : 12 ≤ order) :
    descriptorOffset (2 ^ order) = 2 ^ order - 112 ∧
    descriptorOffset (2 ^ order) + historyDescriptorBytes ≤ 2 ^ order := by
  have factor : 2 ^ order = 128 * 2 ^ (order - 7) := by
    calc
      2 ^ order = (2 : Nat) ^ (7 + (order - 7)) := by
        rw [show 7 + (order - 7) = order by omega]
      _ = 128 * 2 ^ (order - 7) := by rw [Nat.pow_add]
  rw [factor]
  exact (descriptor_layout _ (Nat.two_pow_pos _)).2

theorem descriptor_inside_heap (units blockBase heapEnd : Nat)
    (positive : 0 < units) (allocated : blockBase + 128 * units ≤ heapEnd) :
    blockBase + descriptorOffset (128 * units) + historyDescriptorBytes ≤ heapEnd := by
  have room := (descriptor_layout units positive).2.2
  omega

theorem header_and_records_before_descriptor (blockBytes index : Nat)
    (live : index < recordCapacity blockBytes) :
    buddyHeaderBytes + sentRecordBytes * (index + 1) ≤ descriptorOffset blockBytes := by
  unfold descriptorOffset sentRecordBytes at *
  omega

private theorem zeroWord (memory : ByteMemory) (base address : Nat) :
    storeZeroWord memory base address =
      if base ≤ address ∧ address < base + 8 then 0 else memory address := by
  unfold storeZeroWord
  by_cases inside : base ≤ address ∧ address < base + 8
  · simp only [dif_pos inside, if_pos inside, EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]
    simp
  · simp only [dif_neg inside, if_neg inside]

theorem initialize_history_bytes (memory : ByteMemory) (blockBase blockBytes address : Nat) :
    initializeHistory memory blockBase blockBytes address =
      if blockBase + descriptorOffset blockBytes ≤ address ∧
         address < blockBase + descriptorOffset blockBytes + historyDescriptorBytes
      then 0 else memory address := by
  unfold initializeHistory historyDescriptorBytes
  simp only [zeroWord]
  let base := blockBase + descriptorOffset blockBytes
  change (if base + 16 ≤ address ∧ address < base + 16 + 8 then 0 else
    if base + 8 ≤ address ∧ address < base + 8 + 8 then 0 else
    if base ≤ address ∧ address < base + 8 then 0 else memory address) =
    if base ≤ address ∧ address < base + 24 then 0 else memory address
  by_cases third : base + 16 ≤ address ∧ address < base + 16 + 8
  · rw [if_pos third, if_pos (show base ≤ address ∧ address < base + 24 by omega)]
  by_cases second : base + 8 ≤ address ∧ address < base + 8 + 8
  · rw [if_neg third, if_pos second, if_pos (show base ≤ address ∧ address < base + 24 by omega)]
  by_cases first : base ≤ address ∧ address < base + 8
  · rw [if_neg third, if_neg second, if_pos first,
      if_pos (show base ≤ address ∧ address < base + 24 by omega)]
  · rw [if_neg third, if_neg second, if_neg first,
      if_neg (show ¬ (base ≤ address ∧ address < base + 24) by omega)]

end Quic.ConnNew

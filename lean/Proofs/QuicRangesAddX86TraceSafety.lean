import Proofs.QuicRangesAddX86Data

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.CrxTouches.Registered (Obs)

attribute [local irreducible] memoryBytes listBytes

def DataSafe (os : OS) (l : Layout) (mem : ByteMemory) (trace : List Obs) : Prop :=
  ∀ o ∈ trace, ∀ e ∈ o.data, DataAccess os l mem e

theorem dataSafe_append {os : OS} {l : Layout} {mem : ByteMemory} {a b : List Obs}
    (x : DataSafe os l mem a) (y : DataSafe os l mem b) : DataSafe os l mem (a ++ b) := by
  intro o h
  exact (List.mem_append.mp h).elim (x o) (y o)

theorem dataSafe_nil (os : OS) (l : Layout) (mem : ByteMemory) : DataSafe os l mem [] := by
  simp [DataSafe]

theorem capacity_data (os : OS) (l : Layout) (mem : ByteMemory) (cap : Val)
    (valid : (requestLoan l).Valid) : DataSafe os l mem (capacityTrace l.code l.request cap) := by
  intro o h e hd
  unfold capacityTrace at h
  split at h
  · simp [siteObservation] at h
    rcases h with h|h|h <;> subst o <;> simp at hd
    subst e
    exact read_request os l mem 16 valid (by decide)
  · simp [siteObservation] at h
    rcases h with h|h|h|h|h <;> subst o <;> simp at hd
    subst e
    exact read_request os l mem 16 valid (by decide)

theorem valid_entry_data (os : OS) (l : Layout) (mem : ByteMemory) (cap : Val)
    (rows : (listLoan mem l).Valid) (valid : (requestLoan l).Valid) :
    DataSafe os l mem (validEntryTrace l.code l.list l.request cap) := by
  unfold validEntryTrace
  refine dataSafe_append (dataSafe_append (capacity_data os l mem cap valid) ?_) ?_
  · intro o h e hd
    simp [validationTrace, siteObservation] at h
    rcases h with h|h|h|h|h|h|h <;> subst o <;> simp at hd <;> subst e
    · exact read_header os l mem rows
    · exact read_request os l mem 8 valid (by decide)
    · simpa using read_request os l mem 0 valid (by decide)
  · intro o h e hd
    simp [cursorTrace, siteObservation] at h
    rcases h with h|h|h|h <;> subst o <;> simp at hd

def slotPtr (base : Val) (index : Nat) : Val :=
  base + 8 + BitVec.ofNat 64 (16*index)

theorem slotPtr_add (base : Val) (index part : Nat) :
    slotPtr base index + BitVec.ofNat 64 part = base + BitVec.ofNat 64 (8+16*index+part) := by
  simp [slotPtr, BitVec.ofNat_add, BitVec.add_assoc]

theorem slotPtr_next (base : Val) (index : Nat) : slotPtr base index + 16 = slotPtr base (index+1) := by
  dsimp [slotPtr]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem slotPtr_address (base : Val) (index : Nat) :
    slotPtr base index = BitVec.ofNat 64 (RangesRemove.slotAddress base.toNat index) := by
  simp [slotPtr, RangesRemove.slotAddress, BitVec.ofNat_add, BitVec.add_assoc]

theorem scan_stop_data (os : OS) (l : Layout) (mem : ByteMemory) (index : Nat) (endOfList : Bool)
    (supported : RangesRemove.supportedCapacity (requestAt mem l.request.toNat).capacity)
    (fits : RangesRemove.count mem l.list.toNat ≤ (requestAt mem l.request.toNat).capacity)
    (valid : (listLoan mem l).Valid)
    (inside : endOfList = false → index < RangesRemove.count mem l.list.toNat) :
    DataSafe os l mem (scanStopTrace l.code (slotPtr l.list index) endOfList) := by
  intro o h e data
  cases endOfList
  · simp [scanStopTrace, siteObservation] at h
    rcases h with h|h|h|h <;> subst o <;> simp at data
    subst e
    rw [show slotPtr l.list index + 8#64 = l.list + BitVec.ofNat 64 (8+16*index+8) from slotPtr_add _ _ _]
    exact read_slot os l mem index 8 supported fits valid (inside rfl) (by decide)
  · simp [scanStopTrace, siteObservation] at h
    rcases h with h|h <;> subst o <;> simp at data

theorem scan_prefix_data (os : OS) (l : Layout) (mem : ByteMemory) (index n : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt mem l.request.toNat).capacity)
    (fits : RangesRemove.count mem l.list.toNat ≤ (requestAt mem l.request.toNat).capacity)
    (valid : (listLoan mem l).Valid)
    (inside : index+n ≤ RangesRemove.count mem l.list.toNat) :
    DataSafe os l mem (scanPrefixTrace l.code n (slotPtr l.list index)) := by
  induction n generalizing index with
  | zero => exact dataSafe_nil _ _ _
  | succ n ih =>
    rw [scanPrefixTrace, scanSkipTrace, slotPtr_next]
    refine dataSafe_append (dataSafe_append (scan_stop_data os l mem index false supported fits valid (by omega)) ?_) ?_
    · intro o h e data
      simp [siteObservation] at h
      rcases h with h|h <;> subst o <;> simp at data
    · exact ih (index+1) (by omega)

theorem scanned_data (os : OS) (l : Layout) (mem : ByteMemory) (cap : Val) (index count : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt mem l.request.toNat).capacity)
    (fits : RangesRemove.count mem l.list.toNat ≤ (requestAt mem l.request.toNat).capacity)
    (exactCount : RangesRemove.count mem l.list.toNat = count) (inside : index ≤ count)
    (loans : Loans os.profile image mem l) :
    DataSafe os l mem (scannedTrace l.code l.list l.request cap index count) := by
  unfold scannedTrace
  dsimp only
  have prefixSafe := scan_prefix_data os l mem 0 index supported fits loans.list (by omega)
  have start : slotPtr l.list 0 = l.list+8 := by simp [slotPtr]
  rw [start] at prefixSafe
  refine dataSafe_append (dataSafe_append (dataSafe_append
    (valid_entry_data os l mem cap loans.list loans.request)
    prefixSafe) (scan_stop_data os l mem index _ supported fits loans.list ?_)) ?_
  · intro nonend
    have diff : index ≠ count := by simpa using nonend
    omega
  · split
    · exact dataSafe_nil _ _ _
    · rename_i notEnd
      intro o h e data
      simp [classifyTrace, siteObservation] at h
      rcases h with h|h|h <;> subst o <;> simp at data
      subst e
      have addr : l.list + 8#64 + BitVec.ofNat 64 (16*index) = l.list + BitVec.ofNat 64 (8+16*index+0) := by
        simpa [slotPtr] using slotPtr_add l.list index 0
      rw [addr]
      exact read_slot os l mem index 0 supported fits loans.list (by omega) (by decide)

theorem success_data (os : OS) (l : Layout) (mem : ByteMemory) (index : Nat)
    (valid : (listLoan mem l).Valid) (slot : 8+16*index+16 ≤ listBytes mem l)
    (stack : (stackLoan l os.profile).Valid) :
    DataSafe os l mem (successTrace l.code l.list (slotPtr l.list index) l.stack) := by
  intro o h e data
  simp [successTrace, siteObservation] at h
  rcases h with h|h|h|h|h <;> subst o <;> simp at data <;> subst e
  · have addr : slotPtr l.list index = l.list + BitVec.ofNat 64 (8+16*index) := by
      simpa using slotPtr_add l.list index 0
    rw [addr]
    exact write_list os l mem _ _ valid (by decide) (by omega)
  · rw [show slotPtr l.list index + 8#64 = l.list + BitVec.ofNat 64 (8+16*index+8) from slotPtr_add _ _ _]
    exact write_list os l mem _ _ valid (by decide) (by omega)
  · simpa using write_list os l mem 0 1 valid (by decide) (by omega)
  · exact read_stack os l mem stack

end Quic.RangesAdd.X86_64

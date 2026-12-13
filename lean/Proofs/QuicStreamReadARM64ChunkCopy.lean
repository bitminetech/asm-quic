import Proofs.QuicStreamReadARM64Loans

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

structure CopyRange (k : Public) (s : CPU) (src dst n : Nat) : Prop where
  srcReg : reg s 10 = address k.arena src
  dstReg : reg s 4 = address (destination k).base dst
  source : src + n ≤ k.values.arenaExtent
  destination : dst + n ≤ k.values.count

theorem rangeLoan {os : OS} {k : Public} {base resume : Address} {s : CPU} {src dst n : Nat}
    (geometry : Geometry os.profile k) (fits : destinationFits k.values)
    (baseEq : base = k.entry) (loans : LoopLoans os.profile k s)
    (ready : Ready base resume s)
    (pc : s.pc = site base (if n = 0 then 55 else 47))
    (steps : n = min (reg s 6).toNat (reg s 2).toNat)
    (window : CopyRange k s src dst n) :
    CopyLoan base resume s n := by
  have arena : arenaRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have code : codeRegion os.profile k ∈ readLoans os.profile k := by simp [readLoans]
  have codeSize : (codeRegion os.profile k).size = 264 := by cases os <;> rfl
  refine ⟨ready, steps, pc, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [window.srcReg, address_add]
    have bound := window.source
    exact loans.read _ arena _ 1 (Or.inr rfl) (arenaByte geometry (by omega))
  · intro i hi
    rw [window.dstReg, address_add]
    have bound := window.destination
    exact loans.write _ (destination_address geometry fits (by omega))
  · intro i hi j hj
    rw [window.srcReg, window.dstReg, address_add, address_add]
    intro eq
    have srcBound := window.source
    have dstBound := window.destination
    have read := arenaByte geometry (show src + i < k.values.arenaExtent by omega)
    have write := destination_address geometry fits (show dst + j < k.values.count by omega)
    exact geometry.separate _ (List.mem_cons_of_mem _ arena) _ (eq ▸ write) (read.contains (by decide))
  · intro i hi j hj
    rw [window.dstReg, address_add, baseEq]
    intro eq
    have dstBound := window.destination
    have write := destination_address geometry fits (show dst + i < k.values.count by omega)
    have within := address_within _ (geometry.validReads _ code) j 1 (by decide) (by rw [codeSize]; omega)
    exact geometry.separate _ code _ (eq ▸ write) (within.contains (by decide))
  · intro i hi j hj eq
    rw [window.dstReg, address_add, address_add] at eq
    have dstBound := window.destination
    have same := destinationIndexDistinct geometry fits (dst+i) (dst+j) (by omega) (by omega) eq
    omega

theorem rangeOutputFrame {os : OS} {k : Public} {base resume : Address} {s t : CPU}
    {src dst n : Nat} (geometry : Geometry os.profile k) (fits : destinationFits k.values)
    (window : CopyRange k s src dst n) (copied : CopyResult base resume s t n) :
    ∀ a, ¬ (destination k).Contains a → t.mem.read8 a = s.mem.read8 a := by
  intro a excluded
  apply copied.untouched
  intro j index eq
  have inDestination := fits_output_address geometry fits (show dst + j < k.values.count by
    have bound := window.destination
    omega)
  rw [window.dstReg, address_add] at eq
  exact excluded (eq.symm ▸ inDestination.contains (by decide))

theorem rangeInputFrame {os : OS} {k : Public} {base resume : Address} {s t : CPU}
    {src dst n : Nat} (geometry : Geometry os.profile k) (fits : destinationFits k.values)
    (window : CopyRange k s src dst n) (copied : CopyResult base resume s t n) :
    ∀ r ∈ dataLoans os.profile k, ∀ a w, Within r a w → ∀ i < w,
      t.mem.read8 (address a i) = s.mem.read8 (address a i) := by
  intro r loan a w inside i hi
  apply copied.untouched
  intro j hj overlap
  have bound := window.destination
  have wrote := destination_address geometry fits (show dst + j < k.values.count by omega)
  rw [window.dstReg, address_add] at overlap
  exact within_separate geometry loan inside hi (overlap.symm ▸ wrote)

end Quic.StreamRead.ARM64

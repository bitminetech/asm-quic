import Proofs.QuicRangesAddARM64Fetch
import Proofs.QuicRangesAddReference

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)

private theorem countByte_append (n : Nat) :
    UInt8.ofBitVec ((BitVec.ofNat 64 n + 1).extractLsb' 0 8) = UInt8.ofNat (n + 1) := by
  apply congrArg UInt8.ofBitVec
  change (BitVec.ofNat 64 n + BitVec.ofNat 64 1).extractLsb' 0 8 = BitVec.ofNat 8 (n + 1)
  rw [← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb'_toNat]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- The registered ARM64 append path realizes the independent reference. -/
theorem registered_append (os : OS) (load : Load os.profile) (s : State)
    (entered : Entered (registered os) load s)
    (supported : RangesRemove.supportedCapacity
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity)
    (room : RangesRemove.count (memoryBytes s.mem) (reg s 0).toNat <
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (earlier : ∀ r ∈ active (memoryBytes s.mem) (reg s 0).toNat,
      r.stop < (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start) :
    ∃ t trace, Runs (registered os) load s trace t ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let n := RangesRemove.count m l.list.toNat
  let loan := listLoan m l
  have requestFits : l.request.toNat + 24 ≤ 2 ^ 64 := loans.request
  have req : requestAt m l.request.toNat =
      ⟨⟨s.mem.read64 (reg s 1), s.mem.read64 (reg s 1 + 8)⟩,
        (s.mem.read64 (reg s 1 + 16)).toNat⟩ := by
    simpa [l, layout, m] using requestAt_machine s.mem l.request.toNat requestFits
  let capacity := (requestAt m l.request.toNat).capacity
  have capacityCases : capacity = 4 ∨ capacity = 6 := supported
  have size : loan.size = 8 + 16 * capacity := by
    simp [loan, listLoan, listBytes, capacity, capacityCases, RangesRemove.listSize]
  have fits : l.list.toNat + loan.size ≤ 2 ^ 64 := loans.list
  have headerFits : l.list.toNat < 2 ^ 64 := by omega
  have countNat : n = (s.mem.read8 (reg s 0)).toNat := by
    simpa [n, l, layout, m] using count_machine s.mem l.list.toNat headerFits
  have count : (s.mem.read8 (reg s 0)).zeroExtend 64 = BitVec.ofNat 64 n := by
    rw [countNat]
    bv_omega
  have capEq : capacity = (s.mem.read64 (reg s 1 + 16)).toNat := congrArg Request.capacity req
  have capacityWord : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6 := by
    rw [capEq] at capacityCases
    bv_omega
  have nlt : n < capacity := room
  have wordRoom : BitVec.ofNat 64 n < s.mem.read64 (reg s 1 + 16) := by
    rw [capEq] at nlt
    bv_omega
  have activeFits : l.list.toNat + RangesRemove.listSize n ≤ 2 ^ 64 := by
    rw [size] at fits
    unfold RangesRemove.listSize
    omega
  have events (i : Nat) (hi : i < n) : let ptr := prefixPointer i (reg s 0 + 8)
      ptr ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧
      s.mem.canRead (ptr + 8) 8 = true ∧ s.mem.read64 (ptr + 8) < s.mem.read64 (reg s 1) := by
    dsimp only
    rw [prefixPointer_add]
    have ptrEq : reg s 0 + 8 + BitVec.ofNat 64 (16 * i) =
        BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat i) := by
      simp [RangesRemove.slotAddress, l, layout, BitVec.ofNat_add, BitVec.add_assoc]
    have noWrap : 16 * i < 2 ^ 64 ∧ 16 * n < 2 ^ 64 := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro eq
      have cancel : BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * n) := by bv_omega
      have natEq := congrArg BitVec.toNat cancel
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt noWrap.1, Nat.mod_eq_of_lt noWrap.2] at natEq
      omega
    · have readable := admitted.listRead (8 + 16 * i + 8) 8 (by rw [size]; omega)
      simpa [loan, listLoan, l, layout, BitVec.ofNat_add, BitVec.add_assoc] using readable
    · have member : (⟨s.mem.read64 (BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat i)),
          s.mem.read64 (BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat i) + 8)⟩ : Interval)
          ∈ active m l.list.toNat := by
        rw [active_machine _ _ activeFits]
        apply List.mem_map.mpr
        refine ⟨i, List.mem_range.mpr ?_, rfl⟩
        simpa [l, layout, countNat] using hi
      have h := earlier _ member
      change _ < (requestAt m l.request.toNat).incoming.start at h
      rw [req] at h
      rw [ptrEq]
      exact h
  have disjoint (o : Word) (ho : o.toNat < 368) : l.code + o ≠ l.continuation := by
    intro eq
    apply loans.continuationCode
    have bound : o.toNat < (codeLoan l image).size := by
      change o.toNat < image.length
      rwa [show image.length = 368 by decide]
    have inCode := offset_contains (codeLoan l image) loans.code o.toNat bound
    change (codeLoan l image).Contains (l.code + BitVec.ofNat 64 o.toNat) at inCode
    simpa [eq] using inCode
  have pre := reference_append m l.list.toNat l.request.toNat supported room ordered earlier
  have orderedWord : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1) := by
    change ¬ (requestAt m l.request.toNat).incoming.stop < (requestAt m l.request.toNat).incoming.start at ordered
    simpa [req] using ordered
  obtain ⟨t, trace, steps, _, pc, ok, sp, live, regs, bytes⟩ :=
    append_from_entry l.code l.continuation s loan n admitted.image admitted.live
      admitted.pc disjoint
      (by simpa [loan, listLoan, l, layout] using admitted.listRead 0 1 (by change 1 ≤ loan.size; omega))
      (by simpa [requestLoan, l, layout] using admitted.params 0 8 (by change 8 ≤ 24; decide))
      (by simpa [requestLoan, l, layout] using admitted.params 8 8 (by change 16 ≤ 24; decide))
      (by simpa [requestLoan, l, layout] using admitted.params 16 8 (by change 24 ≤ 24; decide))
      capacityWord orderedWord count wordRoom events admitted.continuation
      loans.list loans.code loans.listCode admitted.listWrite (by rw [size]; omega) rfl
  refine ⟨t, trace, steps, pc, ⟨pc, sp, live, fun r hr => regs r (by exact hr)⟩, ?_, ?_⟩
  · have statusEq : (reference m l.list.toNat l.request.toNat).1 = 0 :=
      congrArg Prod.fst pre
    exact ok.trans (congrArg UInt64.toBitVec statusEq.symm)
  · have memoryEq := congrArg Prod.snd pre
    refine bytes.trans ?_
    apply Eq.symm
    refine memoryEq.trans ?_
    dsimp only
    rw [req]
    have slotEq : RangesRemove.slotAddress l.list.toNat n = loan.base.toNat + (8 + 16 * n) := by
      unfold RangesRemove.slotAddress
      have baseEq : loan.base = l.list := rfl
      rw [baseEq]
      omega
    rw [slotEq, countByte_append]
    rfl

end Quic.RangesAdd.ARM64

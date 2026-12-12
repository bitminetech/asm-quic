import Proofs.QuicRangesAddARM64Fetch
import Proofs.QuicRangesAddReference

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- A disjoint request for a full ACK list returns status 1 with byte rollback. -/
theorem registered_full_ack (os : OS) (load : Load os.profile) (s : State) (index : Nat)
    (entered : ReadEntered os load s)
    (full : RangesRemove.count (memoryBytes s.mem) (reg s 0).toNat = 6)
    (capacity : (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity = 6)
    (ordered : ¬ (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (indexFits : index ≤ 6)
    (earlier : ∀ r ∈ (active (memoryBytes s.mem) (reg s 0).toNat).take index,
      r.stop < (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (gap : ∀ r, ((active (memoryBytes s.mem) (reg s 0).toNat).drop index).head? = some r →
      ¬ r.stop < (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start ∧
        (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop < r.start) :
    ∃ t trace, LocatedRuns os load s trace t ∧ trace.length ≤ 70 ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let list := active m l.list.toNat
  have requestFits : l.request.toNat + 24 ≤ 2 ^ 64 := loans.request
  have req : requestAt m l.request.toNat =
      ⟨⟨s.mem.read64 (reg s 1), s.mem.read64 (reg s 1 + 8)⟩,
        (s.mem.read64 (reg s 1 + 16)).toNat⟩ := by
    simpa [l, layout, m] using requestAt_machine s.mem l.request.toNat requestFits
  have cap : s.mem.read64 (reg s 1 + 16) = 6 := by
    change (requestAt m l.request.toNat).capacity = 6 at capacity
    rw [req] at capacity
    bv_omega
  have countNat : (s.mem.read8 (reg s 0)).toNat = 6 := by
    have eq := count_machine s.mem l.list.toNat l.list.isLt
    rw [show RangesRemove.count m l.list.toNat = 6 from full] at eq
    simpa [l, layout] using eq.symm
  have count : (s.mem.read8 (reg s 0)).zeroExtend 64 = 6 := by bv_omega
  have size : (listLoan m l).size = 104 := by
    have capEq : (requestAt m l.request.toNat).capacity = 6 := capacity
    simp [listLoan, listBytes, capEq, RangesRemove.listSize]
  have listFits : l.list.toNat + RangesRemove.listSize (RangesRemove.count m l.list.toNat) ≤ 2^64 := by
    have valid : l.list.toNat + (listLoan m l).size ≤ 2^64 := loans.list
    rw [size] at valid
    simpa [show RangesRemove.count m l.list.toNat = 6 from full, RangesRemove.listSize] using valid
  let ptr (i : Nat) := prefixPointer i (reg s 0 + 8)
  have addr (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat i) := by
    simp [ptr, prefixPointer_add, RangesRemove.slotAddress, l, layout, BitVec.ofNat_add, BitVec.add_assoc]
  let row (i : Nat) : Interval := ⟨s.mem.read64 (ptr i), s.mem.read64 (ptr i + 8)⟩
  have listEq : list = (List.range 6).map row := by
    unfold list
    rw [active_machine _ _ listFits]
    have countEq : (s.mem.read8 (BitVec.ofNat 64 l.list.toNat)).toNat = 6 := by
      simpa [l, layout] using countNat
    rw [countEq]
    apply List.map_congr_left
    intro i _
    unfold row
    rw [addr]
  have pick (i : Nat) (hi : i < 6) : list[i]? = some (row i) := by
    rw [listEq]
    simp [hi]
  have publicRows : rowAllows s.mem.canRead (reg s 0) (104) := by
    have supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity :=
      Or.inr capacity
    have fitting : RangesRemove.count m l.list.toNat ≤ (requestAt m l.request.toNat).capacity :=
      Nat.le_of_eq (full.trans capacity.symm)
    have limit := publicReadLimit_valid supported fitting
    have readings := admitted.rows
    change rowAllows s.mem.canRead (reg s 0) (publicReadLimit m l) at readings
    rw [limit, show RangesRemove.count m l.list.toNat = 6 from full] at readings
    exact readings
  have canReadSlot (i offset : Nat) (hi : i < 6) (small : offset ≤ 8) :
      s.mem.canRead (ptr i + BitVec.ofNat 64 offset) 8 = true := by
    have readable := publicRows (8 + 16 * i + offset) 8 (by omega) (by omega)
    simpa [listLoan, ptr, prefixPointer_add, l, layout, BitVec.ofNat_add, BitVec.add_assoc] using readable
  have beforeIndex (i : Nat) (hi : i < index) :
      let p := ptr i
      p ≠ reg s 0 + 104 ∧ s.mem.canRead (p + 8) 8 = true ∧
      s.mem.read64 (p + 8) < s.mem.read64 (reg s 1) := by
    have small : i < 6 := by omega
    have member : row i ∈ list.take index := by
      apply List.mem_of_getElem? (i := i)
      rw [List.getElem?_take]
      simp [hi, pick i small]
    have h := earlier (row i) member
    change _ < (requestAt m l.request.toNat).incoming.start at h
    rw [req] at h
    refine ⟨?_, canReadSlot i 8 small (by decide), h⟩
    intro eq
    have unequal : 8 + 16 * i < 104 := by omega
    have ptrEq : BitVec.ofNat 64 (8 + 16 * i) = BitVec.ofNat 64 104 := by
      dsimp only [ptr] at eq
      rw [prefixPointer_add, BitVec.add_assoc] at eq
      have he : (8 : Word) + BitVec.ofNat 64 (16 * i) = 104 := by bv_omega
      simpa [BitVec.ofNat_add] using he
    have natEq := congrArg BitVec.toNat ptrEq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + 16 * i < 2 ^ 64 by omega)] at natEq
    omega
  have disjointGap : let p := ptr index
      p = reg s 0 + 104 ∨
        (s.mem.canRead (p + 8) 8 = true ∧ s.mem.canRead p 8 = true ∧
          (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (p + 8)).toNat ∧
          s.mem.read64 (reg s 1 + 8) < s.mem.read64 p) := by
    by_cases last : index = 6
    · subst index
      left
      dsimp only [ptr]
      rw [prefixPointer_add, BitVec.add_assoc]
      rfl
    · have inside : index < 6 := by omega
      have hd : (list.drop index).head? = some (row index) := by
        rw [List.head?_eq_getElem?, List.getElem?_drop]
        simpa using pick index inside
      have h := gap (row index) hd
      change (¬ (row index).stop < (requestAt m l.request.toNat).incoming.start) ∧
        (requestAt m l.request.toNat).incoming.stop < (row index).start at h
      rw [req] at h
      right
      exact ⟨canReadSlot index 8 inside (by decide), by simpa using canReadSlot index 0 inside (by decide),
        by have := h.1; change ¬ (s.mem.read64 (ptr index + 8)).toNat < (s.mem.read64 (reg s 1)).toNat at this; omega, h.2⟩
  have disjoint (o : Word) (ho : o.toNat < 368) : l.code + o ≠ l.continuation := by
    intro eq
    apply loans.continuationCode
    have bound : o.toNat < (codeLoan l image).size := by
      change o.toNat < image.length
      rwa [show image.length = 368 by decide]
    have inCode := offset_contains (codeLoan l image) loans.code o.toNat bound
    change (codeLoan l image).Contains (l.code + BitVec.ofNat 64 o.toNat) at inCode
    simpa [eq] using inCode
  have header := admitted.header
  have allowedStart : s.mem.canRead (reg s 1) 8 = true := by
    simpa [requestLoan, layout] using admitted.params 0 8 (by change 8 ≤ 24; decide)
  have allowedStop : s.mem.canRead (reg s 1 + 8) 8 = true := by
    simpa [requestLoan, layout] using admitted.params 8 8 (by change 16 ≤ 24; decide)
  have capRead : s.mem.canRead (reg s 1 + 16) 8 = true := by
    simpa [requestLoan, layout] using admitted.params 16 8 (by change 24 ≤ 24; decide)
  have orderedWord : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1) := by
    change ¬ (requestAt m l.request.toNat).incoming.stop < (requestAt m l.request.toNat).incoming.start at ordered
    simpa [req] using ordered
  obtain ⟨t, trace, steps, len, pc, status, mem, sp, live, regs⟩ :=
    reject_ack_from_entry l.code l.continuation s index admitted.image admitted.live admitted.pc
      disjoint header allowedStart allowedStop capRead cap orderedWord count beforeIndex disjointGap admitted.continuation
  have ref := reference_full_ack_gap m l.list.toNat l.request.toNat full capacity ordered
    (list.take index) (list.drop index) (List.take_append_drop index list).symm earlier gap
  refine ⟨t, trace, steps, by omega, pc, ⟨pc, sp, live, fun r hi => regs r (by exact hi)⟩, ?_, ?_⟩
  · have eq : (reference m l.list.toNat l.request.toNat).1 = 1 := congrArg Prod.fst ref
    exact status.trans (congrArg UInt64.toBitVec eq.symm)
  · exact (congrArg memoryBytes mem).trans (congrArg Prod.snd ref).symm

end Quic.RangesAdd.ARM64

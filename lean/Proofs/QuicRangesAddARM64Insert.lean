import Proofs.QuicRangesAddARM64Fetch
import Proofs.QuicRangesAddReference

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- Registered disjoint insertion copies the suffix and commits the exact splice. -/
theorem registered_insert (os : OS) (load : Load os.profile) (s : State) (index : Nat)
    (entered : ReadEntered os load s)
    (capacity : RangesRemove.supportedCapacity
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity)
    (room : RangesRemove.count (memoryBytes s.mem) (reg s 0).toNat <
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (indexFits : index ≤ RangesRemove.count (memoryBytes s.mem) (reg s 0).toNat)
    (earlier : ∀ r ∈ (active (memoryBytes s.mem) (reg s 0).toNat).take index,
      r.stop < (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (gap : ∀ r, ((active (memoryBytes s.mem) (reg s 0).toNat).drop index).head? = some r →
      ¬ r.stop < (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start ∧
        (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop < r.start) :
    ∃ t trace, LocatedRuns os load s trace t ∧ trace.length ≤ 73 ∧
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
  let n := RangesRemove.count m l.list.toNat
  let cap := (requestAt m l.request.toNat).capacity
  let loan := listLoan m l
  have capCases : cap = 4 ∨ cap = 6 := capacity
  have wordCap : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6 := by
    have eq : cap = (s.mem.read64 (reg s 1 + 16)).toNat := congrArg Request.capacity req
    rw [eq] at capCases
    bv_omega
  have countNat : (s.mem.read8 (reg s 0)).toNat = n := by
    have eq := count_machine s.mem l.list.toNat l.list.isLt
    simpa [l, layout, n, m] using eq.symm
  have count : (s.mem.read8 (reg s 0)).zeroExtend 64 = BitVec.ofNat 64 n := by rw [← countNat]; bv_omega
  have nRoom : n < cap := room
  have nBound : n ≤ 5 := by omega
  have wordRoom : BitVec.ofNat 64 n < s.mem.read64 (reg s 1 + 16) := by
    have eq : cap = (s.mem.read64 (reg s 1 + 16)).toNat := congrArg Request.capacity req
    rw [eq] at nRoom
    bv_omega
  have size : loan.size = 8 + 16 * cap := by
    simp [loan, listLoan, listBytes, cap, capCases, RangesRemove.listSize]
  have listFits : l.list.toNat + RangesRemove.listSize (RangesRemove.count m l.list.toNat) ≤ 2^64 := by
    have valid : l.list.toNat + loan.size ≤ 2^64 := loans.list
    rw [size] at valid
    change l.list.toNat + RangesRemove.listSize n ≤ 2^64
    unfold RangesRemove.listSize
    omega
  have indexBound : index ≤ n := indexFits
  let ptr (i : Nat) := prefixPointer i (reg s 0 + 8)
  have addr (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat i) := by
    simp [ptr, prefixPointer_add, RangesRemove.slotAddress, l, layout, BitVec.ofNat_add, BitVec.add_assoc]
  let row (i : Nat) : Interval := ⟨s.mem.read64 (ptr i), s.mem.read64 (ptr i + 8)⟩
  have listEq : list = (List.range n).map row := by
    unfold list
    rw [active_machine _ _ listFits]
    have countEq : (s.mem.read8 (BitVec.ofNat 64 l.list.toNat)).toNat = n := by
      simpa [l, layout] using countNat
    rw [countEq]
    apply List.map_congr_left
    intro i _
    unfold row
    rw [addr]
  have pick (i : Nat) (hi : i < n) : list[i]? = some (row i) := by
    rw [listEq]
    simp [hi]
  have publicRows : rowAllows s.mem.canRead (reg s 0) (8 + 16 * n) := by
    have limit := publicReadLimit_valid (l := l) (memory := m) capacity (Nat.le_of_lt room)
    have readings := admitted.rows
    change rowAllows s.mem.canRead (reg s 0) (publicReadLimit m l) at readings
    rw [limit] at readings
    exact readings
  have canReadSlot (i offset : Nat) (hi : i < n) (small : offset ≤ 8) :
      s.mem.canRead (ptr i + BitVec.ofNat 64 offset) 8 = true := by
    have readable := publicRows (8 + 16 * i + offset) 8 (by omega) (by omega)
    simpa [listLoan, ptr, prefixPointer_add, l, layout, BitVec.ofNat_add, BitVec.add_assoc] using readable
  have beforeIndex (i : Nat) (hi : i < index) :
      let p := ptr i
      p ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧ s.mem.canRead (p + 8) 8 = true ∧
      s.mem.read64 (p + 8) < s.mem.read64 (reg s 1) := by
    have small : i < n := by omega
    have member : row i ∈ list.take index := by
      apply List.mem_of_getElem? (i := i)
      rw [List.getElem?_take]
      simp [hi, pick i small]
    have h := earlier (row i) member
    change _ < (requestAt m l.request.toNat).incoming.start at h
    rw [req] at h
    refine ⟨?_, canReadSlot i 8 small (by decide), h⟩
    intro eq
    have off : 16 * i < 2 ^ 64 ∧ 16 * n < 2 ^ 64 := by omega
    dsimp only [ptr] at eq
    rw [prefixPointer_add] at eq
    have equal : BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * n) := by bv_omega
    have natEq := congrArg BitVec.toNat equal
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off.1, Nat.mod_eq_of_lt off.2] at natEq
    omega
  have disjointGap : let p := ptr index
      p = reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∨
        (s.mem.canRead (p + 8) 8 = true ∧ s.mem.canRead p 8 = true ∧
          (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (p + 8)).toNat ∧
          s.mem.read64 (reg s 1 + 8) < s.mem.read64 p) := by
    by_cases last : index = n
    · subst index
      exact Or.inl (prefixPointer_add n (reg s 0 + 8))
    · have inside : index < n := by omega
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
  obtain ⟨t, trace, steps, len, pc, status, sp, live, regs, bytes⟩ :=
    insert_from_entry l.code l.continuation s loan n index admitted.image admitted.live admitted.pc
      disjoint header allowedStart allowedStop capRead wordCap orderedWord count wordRoom indexBound
      beforeIndex disjointGap admitted.continuation loans.list loans.code loans.listCode publicRows
      admitted.listWrite (by rw [size]; omega) rfl
  have ref := reference_insert m l.list.toNat l.request.toNat capacity room ordered
    (list.take index) (list.drop index) (List.take_append_drop index list).symm earlier gap
  refine ⟨t, trace, steps, by omega, pc, ⟨pc, sp, live, fun r hi => regs r (by exact hi)⟩, ?_, ?_⟩
  · have eq : (reference m l.list.toNat l.request.toNat).1 = 0 := congrArg Prod.fst ref
    exact status.trans (congrArg UInt64.toBitVec eq.symm)
  · have memoryEq := congrArg Prod.snd ref
    refine bytes.trans ?_
    apply Eq.symm
    refine memoryEq.trans ?_
    dsimp only
    rw [req]
    have prefixCount : (list.take index).length = index := by
      rw [List.length_take, listEq, List.length_map, List.length_range, Nat.min_eq_left indexBound]
    have start : RangesRemove.slotAddress l.list.toNat (list.take index).length =
        loan.base.toNat + (8 + 16 * index) := by
      unfold RangesRemove.slotAddress
      rw [prefixCount]
      have eq : loan.base = l.list := rfl
      rw [eq]
      omega
    have finish : RangesRemove.slotAddress l.list.toNat (n + 1) =
        loan.base.toNat + (8 + 16 * n) + 16 := by
      unfold RangesRemove.slotAddress
      have eq : loan.base = l.list := rfl
      rw [eq]
      omega
    have countByte :
        UInt8.ofBitVec ((BitVec.ofNat 64 n + 1).extractLsb' 0 8) = UInt8.ofNat (n + 1) := by
      apply congrArg UInt8.ofBitVec
      change (BitVec.ofNat 64 n + BitVec.ofNat 64 1).extractLsb' 0 8 = BitVec.ofNat 8 (n + 1)
      rw [← BitVec.ofNat_add]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat]
    change _ = _
    rw [start, show RangesRemove.count m l.list.toNat = n from rfl, finish, countByte]
    rfl

end Quic.RangesAdd.ARM64

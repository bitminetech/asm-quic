import Proofs.QuicRangesAddARM64Fetch
import Proofs.QuicRangesAddDeterministic
import Proofs.QuicRangesAddReference

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.CrxTouches.Registered (Chain Obs)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2000000 in
/-- Reaching a disjoint gap preserves the memory and records the original list boundaries. -/
theorem gap_from_entry (base cont : Word) (s : State) (n index : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (headerRead : s.mem.canRead (reg s 0) 1 = true)
    (startRead : s.mem.canRead (reg s 1) 8 = true) (stopRead : s.mem.canRead (reg s 1 + 8) 8 = true)
    (capRead : s.mem.canRead (reg s 1 + 16) 8 = true)
    (supported : s.mem.read64 (reg s 1 + 16) = 4 ∨ s.mem.read64 (reg s 1 + 16) = 6)
    (ordered : ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1))
    (count : (s.mem.read8 (reg s 0)).zeroExtend 64 = BitVec.ofNat 64 n)
    (countFitsWord : ¬ s.mem.read64 (reg s 1 + 16) < BitVec.ofNat 64 n)
    (earlier : ∀ i < index, let ptr := prefixPointer i (reg s 0 + 8)
      ptr ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧
      s.mem.canRead (ptr + 8#64) 8 = true ∧ s.mem.read64 (ptr + 8) < s.mem.read64 (reg s 1))
    (gap : let ptr := prefixPointer index (reg s 0 + 8)
      ptr = reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∨
        (s.mem.canRead (ptr + 8) 8 = true ∧ s.mem.canRead ptr 8 = true ∧
          (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (ptr + 8)).toNat ∧
          s.mem.read64 (reg s 1 + 8) < s.mem.read64 ptr))
    : ∃ t trace, Chain (locatedTransition base cont) s trace t ∧
      trace.length ≤ 22 + 7 * index ∧ t.pc = base + 160 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = .Running ∧ reg t 0 = reg s 0 ∧ reg t 1 = s.mem.read64 (reg s 1) ∧
      reg t 2 = s.mem.read64 (reg s 1 + 8) ∧ reg t 3 = BitVec.ofNat 64 n ∧
      reg t 4 = prefixPointer index (reg s 0 + 8) ∧
      reg t 5 = reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧
      reg t 6 = s.mem.read64 (reg s 1 + 16) ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) := by
  have countFits : ¬ s.mem.read64 (reg s 1 + 16) < (s.mem.read8 (reg s 0)).zeroExtend 64 := by
    rwa [count]
  obtain ⟨scan, front, enter, frontLength, scanPC, scanMem, scanSP, scanRun,
    argStart, argStop, scanCount, cursor, upper, cap, regs, _⟩ :=
    enter_scan base cont s image running pc separate headerRead startRead stopRead capRead
      supported countFits ordered
  have scaled : BitVec.ofNat 64 n <<< (4 : Nat) = BitVec.ofNat 64 (16 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft]
    simp [Nat.shiftLeft_eq, Nat.mul_comm 16]
  rw [count] at scanCount
  rw [count, scaled] at upper
  have stepsEarlier (i : Nat) (hi : i < index) :
      let p := prefixPointer i (reg scan 4)
      p ≠ reg scan 5 ∧ scan.mem.canRead (p + 8) 8 = true ∧ scan.mem.read64 (p + 8) < reg scan 1 := by
    rw [cursor, upper, scanMem, argStart]
    exact earlier i hi
  have scanApart : ∀ offset ∈ ([56, 60, 64, 68, 72, 76, 80] : List Word), base + offset ≠ cont := by
    intro offset member
    apply separate
    simp at member
    rcases member with h | h | h | h | h | h | h <;> rw [h] <;> decide
  obtain ⟨last, middle, skip, middleLength, lastPC, lastMem, lastSP, lastRun, lastPtr, lastRegs, _⟩ :=
    scan_skip_prefix base cont index scan (scanMem.symm ▸ image) scanRun scanPC
      scanApart stepsEarlier
  have same (r : BitVec 5) (h4 : r ≠ 4#5) (h8 : r ≠ 8#5) : reg last r = reg scan r :=
    lastRegs r h4 h8
  have ptr : reg last 4 = prefixPointer index (reg s 0 + 8) := by
    rw [lastPtr, cursor, prefixPointer_add]
  have lastMemory := lastMem.trans scanMem
  have lastUpper := (same 5 (by decide) (by decide)).trans upper
  have lastStart := (same 1 (by decide) (by decide)).trans argStart
  have lastStop := (same 2 (by decide) (by decide)).trans argStop
  have gapLast : reg last 4 = reg last 5 ∨
      (last.mem.canRead (reg last 4 + 8) 8 = true ∧ last.mem.canRead (reg last 4) 8 = true ∧
        (reg last 1).toNat ≤ (last.mem.read64 (reg last 4 + 8)).toNat ∧
        reg last 2 < last.mem.read64 (reg last 4)) := by
    rw [ptr, lastUpper, lastMemory, lastStart, lastStop]
    exact gap
  obtain ⟨atGap, find, throughGap, gapLength, gapPC, gapMem, gapSP, gapRun, gapRegs⟩ :=
    scan_gap_dispatch base cont last (lastMemory.symm ▸ image) lastRun (lastPC.trans scanPC)
      separate gapLast
  have gapMemory := gapMem.trans lastMemory
  have keep (r : BitVec 5) (h4 : r ≠ 4#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) :
      reg atGap r = reg scan r := (gapRegs r h7 h8).trans (same r h4 h8)
  refine ⟨atGap, _, chain_append enter (chain_append skip throughGap), ?_, gapPC, gapMemory,
    gapSP.trans (lastSP.trans scanSP), gapRun, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.length_append, frontLength, middleLength]
    split <;> omega
  · exact (keep 0 (by decide) (by decide) (by decide)).trans (regs _ (Or.inl rfl))
  · exact (keep 1 (by decide) (by decide) (by decide)).trans argStart
  · exact (keep 2 (by decide) (by decide) (by decide)).trans argStop
  · exact (keep 3 (by decide) (by decide) (by decide)).trans scanCount
  · exact (gapRegs 4 (by decide) (by decide)).trans ptr
  · exact (gapRegs 5 (by decide) (by decide)).trans lastUpper
  · exact (keep 6 (by decide) (by decide) (by decide)).trans cap
  · intro r hr
    exact (keep r (by bv_omega) (by bv_omega) (by bv_omega)).trans (regs _ (Or.inr (by bv_omega)))

set_option maxHeartbeats 2000000 in
/-- From the selected slot of a full loss list, widen through its last slot and publish the splice. -/
theorem loss_from_selected (base cont : Word) (s : State) (loan : Region) (first : Nat)
    (image : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 228)
    (separate : ∀ o : Word, o.toNat < 368 → base + o ≠ cont)
    (valid : loan.Valid) (codeValid : (Region.mk base ARM64.image.length).Valid)
    (apart : loan.Disjoint ⟨base, ARM64.image.length⟩)
    (readable : rowAllows s.mem.canRead loan.base 72) (writable : regionAllows s.mem.canWrite loan)
    (fits : 72 ≤ loan.size) (within : first < 4)
    (header : reg s 0 = loan.base) (link : reg s 30 = cont)
    (start : reg s 4 = loan.base + BitVec.ofNat 64 (8 + 16 * first))
    (upper : reg s 5 = loan.base + 72) :
    let slot := RangesRemove.slotAddress loan.base.toNat first
    let dst := RangesRemove.slotAddress loan.base.toNat (first+1)
    let edge := RangesRemove.slotAddress loan.base.toNat 4
    let lastStart := s.mem.read64 (loan.base + 56)
    let lastStop := s.mem.read64 (loan.base + 64)
    let mergedStart := if lastStart < reg s 1 then lastStart else reg s 1
    let mergedStop := if reg s 2 < lastStop then lastStop else reg s 2
    ∃ t trace, Chain (locatedTransition base cont) s trace t ∧ trace.length ≤ 57 ∧
      t.pc = cont ∧ reg t 0 = 0 ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r : BitVec 5, 8#5 < r → reg t r = reg s r) ∧
      memoryBytes t.mem = fun a => if a = loan.base.toNat then UInt8.ofNat (first + 1)
        else if slot ≤ a ∧ a < slot + 8 then
          (EthLib.Base.ByteOrder.toLE 8 mergedStart.toNat).getD (a-slot) 0
        else if slot + 8 ≤ a ∧ a < slot + 16 then
          (EthLib.Base.ByteOrder.toLE 8 mergedStop.toNat).getD (a-slot-8) 0
        else compactBytes (memoryBytes s.mem) dst edge edge a := by
  have low : reg s 5 - 16 = loan.base + 56 := by rw [upper]; bv_omega
  have high : reg s 5 - 8 = loan.base + 64 := by rw [upper]; bv_omega
  have lowRead : s.mem.canRead (reg s 5 - 16) 8 = true := by
    rw [low]
    exact readable 56 8 (by omega) (by omega)
  have highRead : s.mem.canRead (reg s 5 - 8) 8 = true := by
    rw [high]
    exact readable 64 8 (by omega) (by decide)
  obtain ⟨u, front, widen, widenLen, widenPC, widenMem, widenSP, widenLive,
    widenedStart, widenedStop, widenedSource, widenedCount, regs⟩ :=
    loss_widen base cont s image running pc separate lowRead highRead
  have kept (r : BitVec 5) (h1 : r ≠ 1#5) (h2 : r ≠ 2#5) (h3 : r ≠ 3#5)
      (h6 : r ≠ 6#5) (h7 : r ≠ 7#5) (h8 : r ≠ 8#5) : reg u r = reg s r := regs r h1 h2 h3 h6 h7 h8
  have uHeader := (kept 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans header
  have uLink := (kept 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans link
  have uSlot := (kept 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans start
  have uUpper := (kept 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans upper
  have uLast : reg u 6 = loan.base + 72 := widenedSource.trans upper
  have countEq : reg u 3 = BitVec.ofNat 64 (first + 1) := by
    rw [widenedCount, start, header]
    have values : first = 0 ∨ first = 1 ∨ first = 2 ∨ first = 3 := by omega
    rcases values with h | h | h | h <;> rw [h] <;> bv_omega
  obtain ⟨t, tail, compact, compactLen, ended, status, sp, live, finalRegs, bytes⟩ :=
    compact_finalize base cont u loan first 4 4 (widenMem.symm ▸ image) widenLive widenPC
      separate valid codeValid apart (widenMem.symm ▸ readable) (widenMem.symm ▸ writable)
      fits ⟨within, Nat.le_refl _⟩ uHeader uLink uSlot uUpper uLast
  refine ⟨t, _, chain_append widen compact, ?_, ended, status, sp.trans widenSP, live, ?_, ?_⟩
  · rw [List.length_append, widenLen]
    omega
  · intro r hr
    exact (finalRegs r hr).trans (kept r (by bv_omega) (by bv_omega) (by bv_omega)
      (by bv_omega) (by bv_omega) (by bv_omega))
  · have byte : UInt8.ofBitVec ((BitVec.ofNat 64 (first + 1)).extractLsb' 0 8) =
        UInt8.ofNat (first + 1) := by
      apply congrArg UInt8.ofBitVec
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat]
    have mergedStart : reg u 1 = (if s.mem.read64 (loan.base + 56) < reg s 1 then
      s.mem.read64 (loan.base + 56) else reg s 1) := by simpa only [low] using widenedStart
    have mergedStop : reg u 2 = (if reg s 2 < s.mem.read64 (loan.base + 64) then
      s.mem.read64 (loan.base + 64) else reg s 2) := by simpa only [high] using widenedStop
    rw [bytes, countEq, byte, mergedStart, mergedStop, widenMem]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
/-- A full disjoint loss list widens the covered suffix and preserves earlier exact entries. -/
theorem registered_full_loss (os : OS) (load : Load os.profile) (s : State) (index : Nat)
    (entered : ReadEntered os load s)
    (full : RangesRemove.count (memoryBytes s.mem) (reg s 0).toNat = 4)
    (capacity : (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity = 4)
    (ordered : ¬ (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (indexFits : index ≤ 4)
    (earlier : ∀ r ∈ (active (memoryBytes s.mem) (reg s 0).toNat).take index,
      r.stop < (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (gap : ∀ r, ((active (memoryBytes s.mem) (reg s 0).toNat).drop index).head? = some r →
      ¬ r.stop < (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start ∧
        (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop < r.start) :
    ∃ t trace, LocatedRuns os load s trace t ∧ trace.length ≤ 114 ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let list := active m l.list.toNat
  let loan := listLoan m l
  have requestFits : l.request.toNat + 24 ≤ 2 ^ 64 := loans.request
  have req : requestAt m l.request.toNat =
      ⟨⟨s.mem.read64 (reg s 1), s.mem.read64 (reg s 1 + 8)⟩,
        (s.mem.read64 (reg s 1 + 16)).toNat⟩ := by
    simpa [l, layout, m] using requestAt_machine s.mem l.request.toNat requestFits
  have cap : s.mem.read64 (reg s 1 + 16) = 4 := by
    change (requestAt m l.request.toNat).capacity = 4 at capacity
    rw [req] at capacity
    bv_omega
  have countNat : (s.mem.read8 (reg s 0)).toNat = 4 := by
    have eq := count_machine s.mem l.list.toNat l.list.isLt
    rw [show RangesRemove.count m l.list.toNat = 4 from full] at eq
    simpa [l, layout] using eq.symm
  have count : (s.mem.read8 (reg s 0)).zeroExtend 64 = 4 := by bv_omega
  have size : (listLoan m l).size = 72 := by
    have capEq : (requestAt m l.request.toNat).capacity = 4 := capacity
    simp [listLoan, listBytes, capEq, RangesRemove.listSize]
  have listFits : l.list.toNat + RangesRemove.listSize (RangesRemove.count m l.list.toNat) ≤ 2^64 := by
    have valid : l.list.toNat + (listLoan m l).size ≤ 2^64 := loans.list
    rw [size] at valid
    simpa [show RangesRemove.count m l.list.toNat = 4 from full, RangesRemove.listSize] using valid
  let ptr (i : Nat) := prefixPointer i (reg s 0 + 8)
  have addr (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat i) := by
    simp [ptr, prefixPointer_add, RangesRemove.slotAddress, l, layout, BitVec.ofNat_add, BitVec.add_assoc]
  let row (i : Nat) : Interval := ⟨s.mem.read64 (ptr i), s.mem.read64 (ptr i + 8)⟩
  have listEq : list = (List.range 4).map row := by
    unfold list
    rw [active_machine _ _ listFits]
    have countEq : (s.mem.read8 (BitVec.ofNat 64 l.list.toNat)).toNat = 4 := by
      simpa [l, layout] using countNat
    rw [countEq]
    apply List.map_congr_left
    intro i _
    unfold row
    rw [addr]
  have pick (i : Nat) (hi : i < 4) : list[i]? = some (row i) := by
    rw [listEq]
    simp [hi]
  have publicRows : rowAllows s.mem.canRead (reg s 0) (72) := by
    have supported : RangesRemove.supportedCapacity (requestAt m l.request.toNat).capacity :=
      Or.inl capacity
    have fitting : RangesRemove.count m l.list.toNat ≤ (requestAt m l.request.toNat).capacity :=
      Nat.le_of_eq (full.trans capacity.symm)
    have limit := publicReadLimit_valid supported fitting
    have readings := admitted.rows
    change rowAllows s.mem.canRead (reg s 0) (publicReadLimit m l) at readings
    rw [limit, show RangesRemove.count m l.list.toNat = 4 from full] at readings
    exact readings
  have canReadSlot (i offset : Nat) (hi : i < 4) (small : offset ≤ 8) :
      s.mem.canRead (ptr i + BitVec.ofNat 64 offset) 8 = true := by
    have readable := publicRows (8 + 16 * i + offset) 8 (by omega) (by omega)
    simpa [listLoan, ptr, prefixPointer_add, l, layout, BitVec.ofNat_add, BitVec.add_assoc] using readable
  have beforeIndex (i : Nat) (hi : i < index) :
      let p := ptr i
      p ≠ reg s 0 + 72 ∧ s.mem.canRead (p + 8) 8 = true ∧
      s.mem.read64 (p + 8) < s.mem.read64 (reg s 1) := by
    have small : i < 4 := by omega
    have member : row i ∈ list.take index := by
      apply List.mem_of_getElem? (i := i)
      rw [List.getElem?_take]
      simp [hi, pick i small]
    have h := earlier (row i) member
    change _ < (requestAt m l.request.toNat).incoming.start at h
    rw [req] at h
    refine ⟨?_, canReadSlot i 8 small (by decide), h⟩
    intro eq
    have unequal : 8 + 16 * i < 72 := by omega
    have ptrEq : BitVec.ofNat 64 (8 + 16 * i) = BitVec.ofNat 64 72 := by
      dsimp only [ptr] at eq
      rw [prefixPointer_add, BitVec.add_assoc] at eq
      have he : (8 : Word) + BitVec.ofNat 64 (16 * i) = 72 := by bv_omega
      simpa [BitVec.ofNat_add] using he
    have natEq := congrArg BitVec.toNat ptrEq
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + 16 * i < 2 ^ 64 by omega)] at natEq
    omega
  have disjointGap : let p := ptr index
      p = reg s 0 + 72 ∨
        (s.mem.canRead (p + 8) 8 = true ∧ s.mem.canRead p 8 = true ∧
          (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (p + 8)).toNat ∧
          s.mem.read64 (reg s 1 + 8) < s.mem.read64 p) := by
    by_cases last : index = 4
    · subst index
      left
      dsimp only [ptr]
      rw [prefixPointer_add, BitVec.add_assoc]
      rfl
    · have inside : index < 4 := by omega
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
  have total : reg s 0 + 8 + BitVec.ofNat 64 (16 * 4) = reg s 0 + 72 := by
    rw [BitVec.add_assoc]
    rfl
  obtain ⟨u, hTrace, headerRun, hLen, hPC, hMem, hSP, hLive, hList, hStart, hStop,
    hCount, hPtr, hEnd, hCap, hRegs⟩ := gap_from_entry l.code l.continuation s 4 index
      admitted.image admitted.live admitted.pc disjoint header allowedStart allowedStop capRead
      (.inl cap) orderedWord count (by rw [cap]; decide)
      (by intro i hi; simpa only [total] using beforeIndex i hi)
      (by simpa only [total] using disjointGap)
  obtain ⟨v, dTrace, dispatchRun, dLen, dPC, dMem, dSP, dLive, dPtr, dRegs⟩ :=
    loss_dispatch l.code l.continuation u (hMem.symm ▸ admitted.image) hLive hPC disjoint
      hCount (hCap.trans cap)
  let first := min index 3
  have firstSmall : first < 4 := Nat.lt_succ_of_le (Nat.min_le_right _ _)
  have vMem := dMem.trans hMem
  have vHeader : reg v 0 = loan.base := (dRegs 0 (by decide)).trans hList
  have vEnd : reg v 5 = loan.base + 72 := (dRegs 5 (by decide)).trans (hEnd.trans total)
  have vLink : reg v 30 = l.continuation :=
    (dRegs 30 (by decide)).trans ((hRegs 30 (by decide)).trans admitted.continuation)
  have slotPtr : reg v 4 = loan.base + BitVec.ofNat 64 (8 + 16 * first) := by
    have ptrEq : reg u 4 = loan.base + BitVec.ofNat 64 (8 + 16 * index) := by
      rw [hPtr, prefixPointer_add, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have endEq : reg u 5 = loan.base + 72 := hEnd.trans total
    rw [dPtr, ptrEq, endEq]
    by_cases last : index = 4
    · subst index
      change (if loan.base + 72 = loan.base + 72 then loan.base + 72 - 16 else loan.base + 72) =
        loan.base + 56
      simp
      bv_omega
    · have earlier : index ≤ 3 := by omega
      have different : loan.base + BitVec.ofNat 64 (8 + 16 * index) ≠ loan.base + 72 := by
        rcases (show index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 by omega) with h | h | h | h
        all_goals rw [h]; bv_omega
      rw [if_neg different]
      simp [first, Nat.min_eq_left earlier]
  obtain ⟨t, suffix, suffixRun, suffixLen, finished, status, sp, live, regs, bytes⟩ :=
    loss_from_selected l.code l.continuation v loan first (vMem.symm ▸ admitted.image) dLive dPC disjoint
      loans.list loans.code loans.listCode (vMem.symm ▸ publicRows)
      (vMem.symm ▸ admitted.listWrite) (by rw [size]; decide) firstSmall vHeader vLink slotPtr vEnd
  let final := row 3
  have listCount : list.length = 4 := (active_length _ _).trans full
  have lastRow : list.getLast? = some final := by
    have notEmpty : list ≠ [] := by intro h; simp [h] at listCount
    rw [List.getLast?_eq_some_getLast notEmpty, List.getLast_eq_getElem]
    have chosen := pick 3 (by decide)
    rw [List.getElem?_eq_getElem (by rw [listCount]; decide)] at chosen
    have idx : list.length - 1 = 3 := by omega
    simpa only [idx] using chosen
  have inputStart : reg v 1 = s.mem.read64 (reg s 1) := (dRegs 1 (by decide)).trans hStart
  have inputStop : reg v 2 = s.mem.read64 (reg s 1 + 8) := (dRegs 2 (by decide)).trans hStop
  have ptrLast : ptr 3 = loan.base + 56 := by
    dsimp only [ptr]
    rw [prefixPointer_add]
    change reg s 0 + 8 + 48 = reg s 0 + 56
    bv_omega
  have ptrLastStop : ptr 3 + 8 = loan.base + 64 := by rw [ptrLast]; bv_omega
  have firstLen : (list.take index).length = index := by rw [List.length_take, listCount, Nat.min_eq_left indexFits]
  let splice : Splice := ⟨first, 4, hull (requestAt m l.request.toNat).incoming final⟩
  have ref : result (registered os) load s = (0, splice.byteAfter m l.list.toNat 4) := by
    have referenceEq := reference_full_loss_gap m l.list.toNat l.request.toNat full capacity ordered
      (list.take index) (list.drop index) (List.take_append_drop index list).symm earlier gap final lastRow
    rw [firstLen] at referenceEq
    exact referenceEq
  refine ⟨t, _, chain_append headerRun (chain_append dispatchRun suffixRun), ?_, finished,
    ⟨finished, sp.trans (dSP.trans hSP), live, ?_⟩, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro r hr
    exact (regs r hr).trans ((dRegs r (by bv_omega)).trans (hRegs r hr))
  · rw [ref]
    exact status
  · rw [ref]
    change memoryBytes t.mem = splice.byteAfter m l.list.toNat 4
    have expected := byteAfter_compact m l.list.toNat 4 splice ⟨firstSmall, Nat.le_refl _⟩
    have minSelect : (if v.mem.read64 (loan.base + 56) < reg v 1 then
        v.mem.read64 (loan.base + 56) else reg v 1) = splice.interval.start := by
      change _ = (hull (requestAt m l.request.toNat).incoming final).start
      rw [req, vMem, inputStart, ← ptrLast]
      change (if final.start < s.mem.read64 (reg s 1) then final.start else s.mem.read64 (reg s 1)) =
        (if s.mem.read64 (reg s 1) ≤ final.start then s.mem.read64 (reg s 1) else final.start)
      by_cases h : final.start < s.mem.read64 (reg s 1)
      · have inv : ¬ s.mem.read64 (reg s 1) ≤ final.start := Nat.not_le_of_lt h
        rw [if_pos h, if_neg inv]
      · have inv : s.mem.read64 (reg s 1) ≤ final.start := Nat.le_of_not_gt h
        rw [if_neg h, if_pos inv]
    have maxSelect : (if reg v 2 < v.mem.read64 (loan.base + 64) then
        v.mem.read64 (loan.base + 64) else reg v 2) = splice.interval.stop := by
      change _ = (hull (requestAt m l.request.toNat).incoming final).stop
      rw [req, vMem, inputStop, ← ptrLastStop]
      change (if s.mem.read64 (reg s 1 + 8) < final.stop then final.stop else s.mem.read64 (reg s 1 + 8)) =
        (if s.mem.read64 (reg s 1 + 8) ≤ final.stop then final.stop else s.mem.read64 (reg s 1 + 8))
      by_cases h : s.mem.read64 (reg s 1 + 8) < final.stop
      · have inv : s.mem.read64 (reg s 1 + 8) ≤ final.stop := Nat.le_of_lt h
        rw [if_pos h, if_pos inv]
      · rw [if_neg h]
        split
        · bv_omega
        · rfl
    rw [expected, bytes, minSelect, maxSelect, vMem]
    have maintained : 4 + first + 1 - 4 = first + 1 := by omega
    change _ = _
    rw [show 4 + splice.first + 1 - splice.past = first + 1 from maintained]
    rfl

end Quic.RangesAdd.ARM64

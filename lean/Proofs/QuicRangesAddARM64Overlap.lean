import Proofs.QuicRangesAddARM64Fetch
import Proofs.QuicRangesAddOrder
import Proofs.QuicRangesAddDeterministic

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
attribute [local irreducible] reference plan Memory.read64

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2500000 in
/-- A nonempty exact splice uses the fetched overlap scan and the stable compaction loop. -/
theorem registered_overlap (os : OS) (load : Load os.profile) (s : State)
    (front : List Interval) (first : Interval) (rest tail : List Interval)
    (entered : ReadEntered os load s)
    (capacity : RangesRemove.supportedCapacity
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity)
    (fits : RangesRemove.count (memoryBytes s.mem) (reg s 0).toNat ≤
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (listSplit : active (memoryBytes s.mem) (reg s 0).toNat = (front ++ (first :: rest)) ++ tail)
    (exactSplit : exactSplice (active (memoryBytes s.mem) (reg s 0).toNat)
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming =
        ⟨front.length, front.length + (first :: rest).length,
          (first :: rest).foldl hull (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming⟩)
    (earlier : ∀ r ∈ front, r.stop < (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (inner : ∀ r ∈ (first :: rest), r.start ≤ (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop)
    (firstTouch : (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start ≤ first.stop)
    (after : ∀ r ∈ tail, ((first :: rest).foldl hull
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming).stop < r.start) :
    ∃ t trace, LocatedRuns os load s trace t ∧ trace.length ≤ 256 ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let list := active m l.list.toNat
  let index := front.length
  let incoming := (requestAt m l.request.toNat).incoming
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
  have nFit : n ≤ cap := fits
  have nBound : n ≤ 6 := by omega
  have wordFit : ¬ s.mem.read64 (reg s 1 + 16) < BitVec.ofNat 64 n := by
    have eq : cap = (s.mem.read64 (reg s 1 + 16)).toNat := congrArg Request.capacity req
    rw [eq] at nFit
    bv_omega
  have size : loan.size = 8 + 16 * cap := by
    simp [loan, listLoan, listBytes, cap, capCases, RangesRemove.listSize]
  have listFits : l.list.toNat + RangesRemove.listSize (RangesRemove.count m l.list.toNat) ≤ 2^64 := by
    have valid : l.list.toNat + loan.size ≤ 2^64 := loans.list
    rw [size] at valid
    change l.list.toNat + RangesRemove.listSize n ≤ 2^64
    unfold RangesRemove.listSize
    omega
  change list = (front ++ (first :: rest)) ++ tail at listSplit
  have listLen : list.length = n := active_length _ _
  have splitLen : front.length + (first :: rest).length + tail.length = n := by
    rw [listSplit, List.length_append, List.length_append] at listLen
    exact listLen
  have indexBound : index < n := by simp only [List.length_cons] at splitLen; dsimp [index]; omega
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
    have limit := publicReadLimit_valid (l := l) (memory := m) capacity fits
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
    have member : row i ∈ front := by
      have headPart : front = list.take index := by
        rw [listSplit, List.append_assoc]
        simp [index]
      rw [headPart]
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
  have addrApart (i : Nat) (inside : i < n) :
      ptr i ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * n) := by
    intro eq
    dsimp only [ptr] at eq
    rw [prefixPointer_add] at eq
    have equal : BitVec.ofNat 64 (16 * i) = BitVec.ofNat 64 (16 * n) := by bv_omega
    have natEq := congrArg BitVec.toNat equal
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * i < 2^64),
      Nat.mod_eq_of_lt (by omega : 16 * n < 2^64)] at natEq
    omega
  have firstRow : row index = first := by
    have h := pick index indexBound
    rw [listSplit, List.append_assoc, List.getElem?_append_right (by simp [index]),
      show index - front.length = 0 from Nat.sub_self _] at h
    simpa using (Option.some.inj (show some first = some (row index) by simpa using h)).symm
  have firstBound : let p := ptr index
      p ≠ reg s 0 + 8 + BitVec.ofNat 64 (16 * n) ∧
      s.mem.canRead (p + 8) 8 = true ∧ s.mem.canRead p 8 = true ∧
      (s.mem.read64 (reg s 1)).toNat ≤ (s.mem.read64 (p + 8)).toNat ∧
      ¬ s.mem.read64 (reg s 1 + 8) < s.mem.read64 p := by
    have low := firstTouch
    have high := inner first (List.mem_cons_self ..)
    change incoming.start ≤ first.stop at low
    change first.start ≤ incoming.stop at high
    refine ⟨addrApart index indexBound, canReadSlot index 8 indexBound (by decide),
      by simpa using canReadSlot index 0 indexBound (by decide), ?_, ?_⟩
    · change _ ≤ (row index).stop.toNat
      rw [firstRow]
      simpa [incoming, req] using low
    · change ¬ _ < (row index).start
      rw [firstRow]
      have same : incoming.stop = s.mem.read64 (reg s 1 + 8) := by simp [incoming, req]
      rw [← same]
      exact Nat.not_lt_of_ge high
  obtain ⟨u, prefixTrace, prefixRun, prefixLen, prefixPC, prefixMem, prefixSP, prefixLive,
    uList, uStart, uStop, uCount, uFirst, uEdge, uRowStart, uRowStop, uRegs⟩ :=
      choose_first_overlap l.code l.continuation s n index admitted.image admitted.live admitted.pc
        disjoint header allowedStart allowedStop capRead wordCap orderedWord count wordFit
        beforeIndex firstBound
  let past := index + 1 + rest.length
  have pastFits : past ≤ n := by dsimp [past, index]; simp at splitLen; omega
  have firstFits : index < past := by dsimp [past]; omega
  have uCursor (i : Nat) : prefixPointer i (reg u 4 + 16) = ptr (index + 1 + i) := by
    rw [uFirst]
    simp only [ptr, prefixPointer_add, Nat.mul_add, BitVec.ofNat_add]
    bv_omega
  have restRow (i : Nat) (hi : i < rest.length) : row (index + 1 + i) = rest[i] := by
    have h := pick (index + 1 + i) (by dsimp [past] at pastFits; omega)
    rw [listSplit, List.append_assoc, List.getElem?_append_right (by simp [index]; omega)] at h
    have j : index + 1 + i - front.length = i + 1 := by dsimp [index]; omega
    rw [j, List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ,
      List.getElem?_eq_getElem hi] at h
    exact (Option.some.inj h).symm
  have nextTouches : ∀ i < past - (index + 1), let p := prefixPointer i (reg u 4 + 16)
      p ≠ reg u 5 ∧ u.mem.canRead p 8 = true ∧ u.mem.canRead (p + 8) 8 = true ∧
      (u.mem.read64 p).toNat ≤ (reg u 2).toNat := by
    intro i hi
    dsimp only [past] at hi
    have inside : i < rest.length := by omega
    have less : index + 1 + i < n := by dsimp only [past] at pastFits; omega
    dsimp only
    rw [uCursor, uEdge, prefixMem, uStop]
    refine ⟨addrApart _ less, by simpa using canReadSlot _ 0 less (by decide),
      canReadSlot _ 8 less (by decide), ?_⟩
    change (row (index + 1 + i)).start.toNat ≤ _
    rw [restRow i inside]
    have h : rest[i].start ≤ incoming.stop := inner _ (List.mem_cons_of_mem _ (List.getElem_mem inside))
    have equal : incoming.stop = s.mem.read64 (reg s 1 + 8) :=
      congrArg (fun r : Request => r.incoming.stop) req
    rw [equal] at h
    exact h
  have pastMinus : past - (index + 1) = rest.length := by dsimp [past]; omega
  let merge := (first :: rest).foldl hull incoming
  have rightWords : ((List.range (past - (index+1))).map
      (fun i => u.mem.read64 (prefixPointer i (reg u 4 + 16) + 8))) = rest.map (fun r => r.stop) := by
    rw [pastMinus]
    apply List.ext_getElem
    · simp
    · intro i left right
      have inside : i < rest.length := by simpa only [List.length_map] using right
      have endpoint : s.mem.read64 (ptr (index + 1 + i) + 8) = (rest[i]'inside).stop :=
        congrArg (fun r : Interval => r.stop) (restRow i inside)
      simpa only [List.getElem_map, List.getElem_range, uCursor, prefixMem] using endpoint
  have mergedEnd : ((List.range (past - (index+1))).map
      (fun i => u.mem.read64 (prefixPointer i (reg u 4 + 16) + 8))).foldl
      (fun a b : Word => if a < b then b else a)
      (if reg u 2 < reg u 8 then reg u 8 else reg u 2) = merge.stop := by
    rw [rightWords, uRowStop, uStop]
    have firstStop : s.mem.read64 (ptr index + 8) = first.stop := congrArg (fun r : Interval => r.stop) firstRow
    rw [firstStop, ← show incoming.stop = s.mem.read64 (reg s 1 + 8) by simp [incoming, req]]
    rw [show merge.stop = ((first :: rest).foldl hull incoming).stop from rfl,
      fold_hull_stop, List.map_cons, List.foldl_cons]
  have mergedStart : (if reg u 7 < reg u 1 then reg u 7 else reg u 1) = merge.start := by
    rw [uRowStart, uStart]
    have firstStart : s.mem.read64 (ptr index) = first.start := congrArg (fun r : Interval => r.start) firstRow
    rw [firstStart, ← show incoming.start = s.mem.read64 (reg s 1) by simp [incoming, req]]
    have wf := loans.activeOrder capacity fits
    change wellFormed list at wf
    have headValid : first.start ≤ first.stop := wf.1 _ (by rw [listSplit]; simp)
    have order := wf.2
    rw [listSplit, List.append_assoc, List.pairwise_append] at order
    have middleOrder := order.2.1
    rw [List.pairwise_append, List.pairwise_cons] at middleOrder
    have laterStarts : ∀ r ∈ rest, first.stop < r.start := middleOrder.1.1
    change (if first.start < incoming.start then first.start else incoming.start) =
      ((first :: rest).foldl hull incoming).start
    rw [List.foldl_cons]
    exact (fold_hull_start_of_first incoming first rest headValid laterStarts).symm
  have nextGap : let k := past - (index+1)
      let p := prefixPointer k (reg u 4 + 16)
      let endpoint := ((List.range k).map (fun i => u.mem.read64 (prefixPointer i (reg u 4 + 16) + 8))).foldl
        (fun a b : Word => if a < b then b else a)
        (if reg u 2 < reg u 8 then reg u 8 else reg u 2)
      p = reg u 5 ∨ (u.mem.canRead p 8 = true ∧ endpoint < u.mem.read64 p) := by
    dsimp only
    rw [uCursor, mergedEnd, prefixMem, uEdge,
      show index + 1 + (past - (index+1)) = past by omega]
    by_cases last : past = n
    · rw [last]
      exact .inl (prefixPointer_add _ _)
    · have inside : past < n := by omega
      have pickTail := pick past inside
      have offset : past - (front ++ (first :: rest)).length = 0 := by
        simp [past, index]
        omega
      rw [listSplit, List.getElem?_append_right (by simp [past, index]; omega), offset] at pickTail
      have member : row past ∈ tail := List.mem_of_getElem? pickTail
      exact .inr ⟨by simpa using canReadSlot _ 0 inside (by decide), after _ member⟩
  have slotPtr : reg u 4 = loan.base + BitVec.ofNat 64 (8 + 16 * index) := by
    rw [uFirst]
    simp [prefixPointer_add, loan, listLoan, l, layout, BitVec.ofNat_add, BitVec.add_assoc]
  have endPtr : reg u 5 = loan.base + BitVec.ofNat 64 (8 + 16 * n) := by
    rw [uEdge]
    simp [loan, listLoan, l, layout, BitVec.ofNat_add, BitVec.add_assoc]
  obtain ⟨t, suffix, suffixRun, suffixLen, done, status, stack, live, regs, bytes⟩ :=
    merge_from_first l.code l.continuation u loan index past n (prefixMem.symm ▸ admitted.image)
      prefixLive prefixPC disjoint loans.list loans.code loans.listCode
      (prefixMem.symm ▸ publicRows) (prefixMem.symm ▸ admitted.listWrite)
      (by rw [size]; omega) ⟨firstFits, pastFits⟩ uList
      ((uRegs 30 (by decide)).trans admitted.continuation) uCount slotPtr endPtr nextTouches nextGap
  let splice : Splice := ⟨index, past, merge⟩
  have exactRef : exactSplice list incoming = splice := by
    have choose : exactSplice list incoming = ⟨index, index + (first :: rest).length, merge⟩ := exactSplit
    have countOverlap : index + (first :: rest).length = past := by
      simp only [past, List.length_cons]
      omega
    rw [choose, countOverlap]
  have choice : plan list (requestAt m l.request.toNat) = (0, some splice) := by
    have bad : ¬ ((cap ≠ 4 ∧ cap ≠ 6) ∨ cap < list.length ∨ incoming.stop < incoming.start) := by
      rw [listLen]
      intro invalid
      rcases invalid with unsupported | tooMany | reversed
      · rcases capCases with h | h
        · exact unsupported.1 h
        · exact unsupported.2 h
      · exact Nat.not_lt_of_ge nFit tooMany
      · exact ordered reversed
    have overlap : splice.first < splice.past ∨ list.length < cap := .inl firstFits
    unfold plan
    rw [if_neg bad, show exactSplice list (requestAt m l.request.toNat).incoming = splice from exactRef,
      if_pos overlap]
  have referenceEq : result (registered os) load s = (0, splice.byteAfter m l.list.toNat n) := by
    change reference m l.list.toNat l.request.toNat = _
    unfold reference
    rw [show plan (active m l.list.toNat) (requestAt m l.request.toNat) = _ from choice]
  refine ⟨t, _, chain_append prefixRun suffixRun, ?_, done,
    ⟨done, stack.trans prefixSP, live, fun r h => (regs r h).trans (uRegs r h)⟩, ?_, ?_⟩
  · rw [List.length_append]
    have iBound : index ≤ 6 := by omega
    have pastBound : past - (index + 1) ≤ 6 := by omega
    have tailBound : n - (index + 1) ≤ 6 := by omega
    omega
  · rw [referenceEq]
    exact status
  · rw [referenceEq]
    change memoryBytes t.mem = splice.byteAfter m l.list.toNat n
    have expected := byteAfter_compact m l.list.toNat n splice ⟨firstFits, pastFits⟩
    let pos := RangesRemove.slotAddress loan.base.toNat index
    let combined := ((List.range (past - (index+1))).map
      (fun i => u.mem.read64 (prefixPointer i (reg u 4 + 16) + 8))).foldl
      (fun a b : Word => if a < b then b else a)
      (if reg u 2 < reg u 8 then reg u 8 else reg u 2)
    change memoryBytes t.mem = (fun a => if a = loan.base.toNat then
      UInt8.ofBitVec ((BitVec.ofNat 64 (n + index + 1 - past)).extractLsb' 0 8)
      else if pos ≤ a ∧ a < pos + 8 then
        (EthLib.Base.ByteOrder.toLE 8 (if reg u 7 < reg u 1 then reg u 7 else reg u 1).toNat).getD (a-pos) 0
      else if pos + 8 ≤ a ∧ a < pos + 16 then
        (EthLib.Base.ByteOrder.toLE 8 combined.toNat).getD (a-pos-8) 0
      else compactBytes (memoryBytes u.mem) (RangesRemove.slotAddress loan.base.toNat (index+1))
        (RangesRemove.slotAddress loan.base.toNat past) (RangesRemove.slotAddress loan.base.toNat n) a) at bytes
    have combinedEnd : combined = merge.stop := mergedEnd
    rw [expected, bytes, mergedStart, combinedEnd, prefixMem]
    have byte : UInt8.ofBitVec ((BitVec.ofNat 64 (n + index + 1 - past)).extractLsb' 0 8) =
        UInt8.ofNat (n + index + 1 - past) := by
      apply congrArg UInt8.ofBitVec
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.extractLsb'_toNat]
    rw [byte]
    rfl

/-- Covers every admitted overlap independently of its index and number of absorbed intervals. -/
theorem registered_exact_overlap (os : OS) (load : Load os.profile) (s : State)
    (entered : ReadEntered os load s)
    (capacity : RangesRemove.supportedCapacity
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity)
    (fits : RangesRemove.count (memoryBytes s.mem) (reg s 0).toNat ≤
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming.start)
    (overlap :
      let splice := exactSplice (active (memoryBytes s.mem) (reg s 0).toNat)
        (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming
      splice.first < splice.past) :
    ∃ t trace, LocatedRuns os load s trace t ∧ trace.length ≤ 256 ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  let rows := active (memoryBytes s.mem) (reg s 0).toNat
  let incoming := (requestAt (memoryBytes s.mem) (reg s 1).toNat).incoming
  have orderedRows : wellFormed rows := entered.2.activeOrder capacity fits
  obtain ⟨front, mid, tail, split, splice, earlier, inside, chosen, after⟩ :=
    exactSplice_window rows incoming orderedRows
  cases mid with
  | nil =>
    change (exactSplice rows incoming).first < (exactSplice rows incoming).past at overlap
    rw [splice] at overlap
    simp at overlap
  | cons first rest =>
    exact registered_overlap os load s front first rest tail entered capacity fits ordered split
      splice earlier inside (chosen first (by simp)) after

end Quic.RangesAdd.ARM64

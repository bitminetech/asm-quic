import Proofs.QuicRangesAddX86Coalesce
import Proofs.QuicRangesAddOrder
import Proofs.QuicRangesAddX86TraceSafety

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)
attribute [local irreducible] reference plan

def exactOverlapTrace (l : Layout) (cap : Val) (index past count : Nat) : List Obs :=
  (((scannedTrace l.code l.list l.request cap index count ++
      overlapSetupTrace l.code (slotPtr l.list index)) ++
      overlapPrefixTrace l.code (past-(index+1)) (slotPtr l.list (index+1))) ++
      overlapDispatchTrace l.code (slotPtr l.list past) (decide (past=count))) ++
    compactFinalTrace l.code l.list l.stack index past count

set_option maxHeartbeats 2500000 in
/-- A normalized nonempty splice reaches the fetched overlap initialization. -/
theorem registered_overlap_entry (os : OS) (load : Load os.profile) (s : Cpu)
    (front : List Interval) (first : Interval) (rest tail : List Interval)
    (entered : Entered (registered os) load s)
    (supported : RangesRemove.supportedCapacity (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (fits : RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat ≤
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (listSplit : active (memoryBytes s.mem) s.regs.rdi.toNat = (front ++ (first :: rest)) ++ tail)
    (early : ∀ r ∈ front, r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (touch : first.start ≤ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop)
    (firstTouch : (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start ≤ first.stop) :
    let l := layout load s
    let count := RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat
    let ptr (i : Nat) := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
    let incoming := (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming
    ∃ x trace, Chain (transition l.code l.continuation) s trace x ∧
      trace.length ≤ 23 + 6 * front.length ∧
      trace = scannedTrace l.code l.list l.request
        (BitVec.ofNat 64 (requestAt (memoryBytes s.mem) l.request.toNat).capacity) front.length count ∧
      x.rip = address l.code 87 ∧
      x.ms = none ∧ x.mem = s.mem ∧ x.regs.rdi = s.regs.rdi ∧
      x.regs.rsp = s.regs.rsp ∧ x.regs.rcx = ptr front.length ∧ x.regs.r8 = ptr count ∧
      x.regs.rax = BitVec.ofNat 64 count ∧ x.regs.rsi = incoming.start ∧
      x.regs.rdx = incoming.stop ∧ x.regs.r10 = first.start ∧
      (∀ r, preserved r → x.regs.get r = s.regs.get r) := by
  let index := front.length
  have indexFits : index ≤ RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat := by
    have h := active_length (memoryBytes s.mem) s.regs.rdi.toNat
    rw [listSplit] at h
    simp only [List.length_append, List.length_cons] at h
    dsimp [index]
    omega
  have earlier : ∀ r ∈ (active (memoryBytes s.mem) s.regs.rdi.toNat).take index,
      r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start := by
    simpa [listSplit, List.append_assoc, index] using early
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let entries := active m s.regs.rdi.toNat
  let count := RangesRemove.count m s.regs.rdi.toNat
  let req := requestAt m s.regs.rsi.toNat
  let cap := s.mem.readSize .q (s.regs.rsi + 16)
  have requestFits : s.regs.rsi.toNat + 24 ≤ 2^64 := loans.request
  have requestWord : req = ⟨⟨s.mem.readSize .q s.regs.rsi,
      s.mem.readSize .q (s.regs.rsi + 8)⟩, cap.toNat⟩ := by
    simpa [req, m, cap] using requestAt_machine s.mem s.regs.rsi.toNat requestFits
  have countWord : count = (entryCount s).toNat := by
    rw [entryCount, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    simpa [count, m] using count_machine s.mem s.regs.rdi.toNat s.regs.rdi.isLt
  have room : (entryCount s).toNat ≤ cap.toNat := by
    change count ≤ req.capacity at fits
    rw [countWord, requestWord] at fits
    exact fits
  have supportedWord : cap = 4 ∨ cap = 6 := by
    change req.capacity = 4 ∨ req.capacity = 6 at supported
    rw [requestWord] at supported
    exact supported.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  have countSmall : count ≤ 6 := by
    have small : req.capacity ≤ 6 := by
      rw [requestWord]
      change cap.toNat ≤ 6
      rcases supportedWord with h | h <;> rw [h] <;> decide
    exact Nat.le_trans fits small
  have noReverse : (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 8)).toNat := by
    change ¬ req.incoming.stop < req.incoming.start at ordered
    rw [requestWord] at ordered
    exact Nat.le_of_not_gt ordered
  let rows := listLoan m l
  have listSize : rows.size = RangesRemove.listSize req.capacity := by
    change (listLoan m l).size = _
    unfold listLoan listBytes
    dsimp only [l, layout]
    rw [if_pos (show req.capacity = 4 ∨ req.capacity = 6 from supported)]
  have footprint : 8 + 16 * count ≤ rows.size := by
    rw [listSize, RangesRemove.listSize]
    change count ≤ req.capacity at fits
    omega
  have extent : s.regs.rdi.toNat + rows.size ≤ 2 ^ 64 := loans.list
  have countEnd : RangesRemove.slotAddress s.regs.rdi.toNat count ≤ 2^64 := by
    unfold RangesRemove.slotAddress
    omega
  let ptr (i : Nat) := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
  have ptrEq (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat i) := by
    simp [ptr, RangesRemove.slotAddress, BitVec.ofNat_add, BitVec.add_assoc]
  have ptrEnd (i : Nat) (hi : i ≤ count) : ptr i = ptr count ↔ i = count := by
    constructor
    · intro eq
      have reduced : BitVec.ofNat 64 (16*i) = BitVec.ofNat 64 (16*count) := by
        change s.regs.rdi + 8 + BitVec.ofNat 64 (16*i) = s.regs.rdi + 8 + BitVec.ofNat 64 (16*count) at eq
        bv_omega
      have num := congrArg BitVec.toNat reduced
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16 * i < 2^64),
        Nat.mod_eq_of_lt (by omega : 16 * count < 2^64)] at num
      omega
    · rintro rfl
      rfl
  let row (i : Nat) := entryAt m (RangesRemove.slotAddress s.regs.rdi.toNat i)
  have rowWord (i : Nat) (hi : i < count) :
      row i = ⟨s.mem.readSize .q (ptr i), s.mem.readSize .q (ptr i + 8)⟩ := by
    rw [ptrEq]
    apply entryAt_machine
    simp only [RangesRemove.slotAddress] at countEnd ⊢
    omega
  have rowAt (i : Nat) (hi : i < count) : entries[i]? = some (row i) := by
    simp [entries, active, hi, row, count]
  have earlierWord (i : Nat) (hi : i < index) :
      (s.mem.readSize .q (ptr i + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat := by
    have n : i < count := by change index ≤ count at indexFits; omega
    have member : row i ∈ entries.take index := by
      apply List.mem_of_getElem? (i := i)
      simp [hi, rowAt i n]
    have h := earlier (row i) member
    change (row i).stop < req.incoming.start at h
    rw [requestWord, rowWord i (by omega)] at h
    exact h
  have firstIndex : index < count := by
    have h := active_length m s.regs.rdi.toNat
    rw [listSplit] at h
    simp only [List.length_append, List.length_cons] at h
    dsimp [count, index]
    omega
  have headRow : row index = first := by
    have pick := rowAt index firstIndex
    rw [show entries = (front ++ first :: rest) ++ tail from listSplit, List.append_assoc,
      List.getElem?_append_right (by simp [index])] at pick
    simpa [index] using pick.symm
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address load.actualEntry off ≠ l.continuation :=
    fun off member => offset_apart os load s loans off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have branches (xs : List Nat) (checked : xs.all (· ∈ offsets) = true) :
      ∀ off ∈ xs, canonical (address load.actualEntry off) = true :=
    fun off member => admitted.codeCanonical off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  obtain ⟨u, setupTrace, setup, suLen, suShape, uPc, uLive, uMem, uRegs⟩ :=
    enter_valid l.code l.continuation s admitted.image admitted.pc admitted.live
      (offset_apart os load s loans) admitted.codeCanonical supportedWord (room) noReverse
  have inList (i : Nat) (hi : i < index) : u.regs.rcx + BitVec.ofNat 64 (16 * i) ≠ u.regs.r8 := by
    rw [uRegs, ← countWord]
    change ptr i ≠ ptr count
    have h : i < count := by change index ≤ count at indexFits; omega
    exact fun eq => Nat.ne_of_lt h ((ptrEnd i (Nat.le_of_lt h)).mp eq)
  have beforeIndex (i : Nat) (hi : i < index) :
      (u.mem.readSize .q (u.regs.rcx + BitVec.ofNat 64 (16 * i) + 8)).toNat < u.regs.rsi.toNat := by
    rw [uRegs, uMem]
    exact earlierWord i hi
  obtain ⟨v, scanned, advance, scanLen, scanShape, vPc, vLive, vMem, vRegs⟩ :=
    scan_prefix l.code l.continuation u index (uMem.symm ▸ admitted.image) uPc uLive
      (bound _ (by decide +kernel)) (admitted.codeCanonical 62 (by decide +kernel)) inList beforeIndex
  have vMem' := vMem.trans uMem
  have vEnd : v.regs.rcx = v.regs.r8 ↔ index = count := by
    rw [vRegs, uRegs, ← countWord]
    exact ptrEnd index indexFits
  have stops : v.regs.rcx = v.regs.r8 ∨
      v.regs.rsi.toNat ≤ (v.mem.readSize .q (v.regs.rcx + 8)).toNat := by
    right
    rw [vMem', vRegs, uRegs]
    have h : req.incoming.start ≤ first.stop := firstTouch
    rw [← headRow, rowWord index firstIndex, requestWord] at h
    exact h
  obtain ⟨w, selected, select, selLen, selShape, wPc, wLive, wMem, wRegs⟩ :=
    scan_stop l.code l.continuation v (vMem'.symm ▸ admitted.image) (vPc.trans uPc) vLive
      (bound _ (by decide +kernel)) (branches _ (by decide +kernel)) stops
  have headRun := chain_join (chain_join setup advance) select
  have headLen : (setupTrace ++ scanned ++ selected).length ≤ 20 + 6 * index := by
    simp only [List.length_append]
    omega
  have wMem' := wMem.trans vMem'
  rw [if_neg (fun eq => Nat.ne_of_lt firstIndex (vEnd.mp eq))] at wPc
  obtain ⟨x, matched, classify, matLen, matShape, xPc, xLive, xMem, xRegs⟩ :=
    classify_candidate l.code l.continuation w (wMem'.symm ▸ admitted.image) wPc wLive
      (bound _ (by decide +kernel)) (admitted.codeCanonical 138 (by decide +kernel))
  have touching : ¬ w.regs.rdx.toNat < (w.mem.readSize .q w.regs.rcx).toNat := by
    rw [wMem', wRegs, vRegs, uRegs]
    have h : first.start ≤ req.incoming.stop := touch
    rw [← headRow, rowWord index firstIndex, requestWord] at h
    exact Nat.not_lt_of_ge h
  rw [if_neg touching] at xPc
  have regEq := xRegs
  rw [wMem', wRegs, vRegs, uRegs, ← countWord] at regEq
  have atFirst : s.mem.readSize .q (ptr index) = first.start := by
    rw [rowWord index firstIndex] at headRow
    exact congrArg (fun r : Interval => r.start) headRow
  rw [show s.regs.rdi + 8 + BitVec.ofNat 64 (16 * index) = ptr index from rfl, atFirst] at regEq
  refine ⟨x, _, chain_join headRun classify, ?_, ?_, xPc, xLive, xMem.trans wMem', ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, matLen]
    omega
  · have notLast : index ≠ count := Nat.ne_of_lt firstIndex
    have notEdge : v.regs.rcx ≠ v.regs.r8 := fun h => notLast (vEnd.mp h)
    rw [suShape, scanShape, selShape, matShape, decide_eq_false notEdge, wRegs, vRegs, uRegs]
    have capEq : BitVec.ofNat 64 req.capacity = cap := by rw [requestWord]; simp
    change _ = scannedTrace l.code s.regs.rdi s.regs.rsi (BitVec.ofNat 64 req.capacity) index count
    rw [capEq, scannedTrace, if_neg notLast, decide_eq_false notLast]
  · rw [regEq]
  · rw [regEq]
  · rw [regEq]
  · rw [regEq]
  · rw [regEq, show RangesRemove.count m s.regs.rdi.toNat = (entryCount s).toNat from countWord]
    simp
  · rw [regEq, show requestAt m s.regs.rsi.toNat = _ from requestWord]
  · rw [regEq, show requestAt m s.regs.rsi.toNat = _ from requestWord]
  · rw [regEq]
  · intro r hold
    rw [regEq]
    rcases hold with h | h | h | h | h | h <;> subst r <;> rfl


theorem lower_hull (a b : Interval) : lower b.start a.start = (hull a b).start := by
  unfold lower hull
  by_cases lt : b.start < a.start
  · have nat : b.start.toNat < a.start.toNat := lt
    rw [if_pos nat, if_neg (BitVec.not_le.mpr lt)]
  · have nat : ¬ b.start.toNat < a.start.toNat := lt
    rw [if_neg nat, if_pos (BitVec.not_lt.mp lt)]

theorem upper_hull (a b : Interval) : upper b.stop a.stop = (hull a b).stop := by
  unfold upper hull
  by_cases lt : a.stop < b.stop
  · have nat : a.stop.toNat < b.stop.toNat := lt
    rw [if_pos nat, if_pos (BitVec.le_of_lt lt)]
  · have nat : ¬ a.stop.toNat < b.stop.toNat := lt
    by_cases eq : a.stop = b.stop
    · simp [eq]
    · have no : ¬ a.stop ≤ b.stop := by
        intro le
        exact lt (by bv_omega)
      rw [if_neg nat, if_neg no]

/-- The scan's endpoint fold reads the same words as the ordered interval fold. -/
theorem extendStop_fold (mem : Mem) (slot : Nat → Val)
    (advance : ∀ i, slot i + 16 = slot (i+1))
    (first : Nat) (touches : List Interval) (incoming : Interval)
    (rows : ∀ i r, touches[i]? = some r → mem.readSize .q (slot (first+i) + 8) = r.stop) :
    extendStop mem touches.length (slot first) incoming.stop = (touches.foldl hull incoming).stop := by
  induction touches generalizing first incoming with
  | nil => rfl
  | cons r rest ih =>
    rw [List.length_cons, extendStop, advance, List.foldl_cons]
    have stop := rows 0 r rfl
    rw [Nat.add_zero] at stop
    rw [stop, upper_hull]
    apply ih
    intro i q h
    have read := rows (i+1) q h
    rwa [show first + (i+1) = first+1+i by omega] at read

set_option maxHeartbeats 5500000 in
theorem registered_overlap (os : OS) (load : Load os.profile) (s : Cpu)
    (front : List Interval) (first : Interval) (rest tail : List Interval)
    (entered : Entered (registered os) load s)
    (supported : RangesRemove.supportedCapacity (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (fits : RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat ≤
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (listSplit : active (memoryBytes s.mem) s.regs.rdi.toNat = (front ++ (first :: rest)) ++ tail)
    (exactSplit : exactSplice (active (memoryBytes s.mem) s.regs.rdi.toNat)
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming =
        ⟨front.length, front.length + (first :: rest).length,
          (first :: rest).foldl hull (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming⟩)
    (early : ∀ r ∈ front, r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (inner : ∀ r ∈ (first :: rest), r.start ≤ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop)
    (firstTouch : (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start ≤ first.stop)
    (after : ∀ r ∈ tail, ((first :: rest).foldl hull
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming).stop < r.start) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 256 ∧
      (let l := layout load s
       let m := memoryBytes s.mem
       trace = exactOverlapTrace l (BitVec.ofNat 64 (requestAt m l.request.toNat).capacity)
         front.length (front.length+1+rest.length) (RangesRemove.count m l.list.toNat)) ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  let l := layout load s
  let m := memoryBytes s.mem
  let entries := active m s.regs.rdi.toNat
  let count := RangesRemove.count m s.regs.rdi.toNat
  let req := requestAt m s.regs.rsi.toNat
  let index := front.length
  let past := index + 1 + rest.length
  let ptr (i : Nat) := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
  let merged := (first :: rest).foldl hull req.incoming
  obtain ⟨admitted, loans⟩ := entered
  have listLen : entries.length = count := active_length _ _
  have splitLen : past + tail.length = count := by
    rw [show entries = (front ++ (first :: rest)) ++ tail from listSplit] at listLen
    simpa [past, index, List.length_append, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using listLen
  have caps : req.capacity = 4 ∨ req.capacity = 6 := supported
  have nFit : count ≤ req.capacity := fits
  have nSmall : count ≤ 6 := by omega
  have indexPast : index < past := by dsimp [past]; omega
  have pastBound : past ≤ count := by omega
  have fitsList : 8 + 16 * count ≤ (listLoan m l).size := by
    unfold listLoan listBytes
    dsimp only [l, layout]
    rw [if_pos caps]
    unfold RangesRemove.listSize
    change 8 + 16 * count ≤ 8 + 16 * req.capacity
    omega
  have extent : s.regs.rdi.toNat + (listLoan m l).size ≤ 2 ^ 64 := loans.list
  have ptrEq (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat i) := by
    simp [ptr, RangesRemove.slotAddress, BitVec.ofNat_add, BitVec.add_assoc]
  have ptrAdd (i j : Nat) : ptr i + BitVec.ofNat 64 (16*j) = ptr (i+j) := by
    simp [ptr, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have ptrNext (i : Nat) : ptr i + 16 = ptr (i+1) := by simpa using ptrAdd i 1
  have ptrInject {i j : Nat} (hi : i ≤ count) (hj : j ≤ count) (eq : ptr i = ptr j) : i = j := by
    dsimp [ptr] at eq
    have small : BitVec.ofNat 64 (16*i) = BitVec.ofNat 64 (16*j) := by bv_omega
    have num := congrArg BitVec.toNat small
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at num
    omega
  have rowWord (i : Nat) (hi : i < count) (r : Interval) (atRow : entries[i]? = some r) :
      (⟨s.mem.readSize .q (ptr i), s.mem.readSize .q (ptr i + 8)⟩ : Interval) = r := by
    have row : entries[i]? = some (entryAt m (RangesRemove.slotAddress s.regs.rdi.toNat i)) := by
      simp [entries, active, hi, count]
    rw [row, Option.some.injEq] at atRow
    rw [ptrEq, ← atRow]
    symm
    apply entryAt_machine
    simp only [RangesRemove.slotAddress]
    omega
  have firstAt : entries[index]? = some first := by
    rw [show entries = (front ++ (first :: rest)) ++ tail from listSplit, List.append_assoc,
      List.getElem?_append_right (by simp [index])]
    simp [index]
  have restAt (i : Nat) (r : Interval) (row : rest[i]? = some r) :
      entries[index+1+i]? = some r := by
    have hi : i < rest.length := List.getElem?_eq_some_iff.mp row |>.choose
    rw [show entries = (front ++ (first :: rest)) ++ tail from listSplit,
      List.getElem?_append_left (by simp [index]; omega),
      List.getElem?_append_right (by dsimp [index]; omega)]
    rw [show index+1+i-front.length = i+1 by dsimp [index]; omega]
    exact row
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address load.actualEntry off ≠ l.continuation :=
    fun off member => offset_apart os load s loans off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  obtain ⟨x, head, headRun, headLen, headShape, xPc, xLive, xMem, xList, xStack, xFirst, xEdge,
      xCount, xStart, xStop, xCandidate, xPres⟩ :=
    registered_overlap_entry os load s front first rest tail ⟨admitted, loans⟩
      supported fits ordered listSplit early (inner first (by simp)) firstTouch
  obtain ⟨u, setup, setupRun, setupLen, setupShape, uPc, uLive, uMem, uRegs⟩ := overlap_setup l.code
    l.continuation x (xMem.symm ▸ admitted.image) xPc xLive (bound _ (by decide +kernel))
  have uBytes : u.mem = s.mem := uMem.trans xMem
  have uFirst : u.regs.rcx = ptr index := by rw [uRegs]; exact xFirst
  have uEdge : u.regs.r8 = ptr count := by rw [uRegs]; exact xEdge
  have uCursor : u.regs.r9 = ptr (index+1) := by rw [uRegs]; change x.regs.rcx+16 = _; rw [xFirst, ptrNext]
  have firstStop : s.mem.readSize .q (ptr index+8) = first.stop :=
    congrArg (fun r : Interval => r.stop) (rowWord index (by omega) first firstAt)
  have uStart : u.regs.rsi = (hull req.incoming first).start := by
    rw [uRegs]
    change lower x.regs.r10 x.regs.rsi = _
    rw [xCandidate, xStart, lower_hull]
  have uStop : u.regs.rdx = (hull req.incoming first).stop := by
    rw [uRegs]
    change upper (x.mem.readSize .q (x.regs.rcx+8)) x.regs.rdx = _
    rw [xMem, xFirst, firstStop, xStop, upper_hull]
  have uCount : u.regs.rax = BitVec.ofNat 64 count := by rw [uRegs]; exact xCount
  have uCountNat : u.regs.rax.toNat = count := by rw [uCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have activeScan (i : Nat) (hi : i < rest.length) :
      u.regs.r9 + BitVec.ofNat 64 (16*i) ≠ u.regs.r8 := by
    rw [uCursor, uEdge, ptrAdd]
    exact fun eq => by have h := ptrInject (by omega) (by omega) eq; omega
  have insideScan (i : Nat) (hi : i < rest.length) :
      (u.mem.readSize .q (u.regs.r9 + BitVec.ofNat 64 (16*i))).toNat ≤ u.regs.rdx.toNat := by
    let r := rest[i]
    have atRest : rest[i]? = some r := List.getElem?_eq_getElem hi
    rw [uBytes, uCursor, ptrAdd, uStop]
    have word : s.mem.readSize .q (ptr (index+1+i)) = r.start :=
      congrArg (fun r : Interval => r.start) (rowWord _ (by omega) r (restAt i r atRest))
    rw [word]
    have h := inner r (by simp [r, List.getElem_mem])
    exact Nat.le_trans h (by rw [← upper_hull]; exact upper_bound _ _)
  obtain ⟨v, scan, scanRun, scanLen, scanShape, vPc, vLive, vMem, vRegs⟩ :=
    overlap_prefix l.code l.continuation u rest.length (uBytes.symm ▸ admitted.image)
      uPc uLive (offset_apart os load s loans) admitted.codeCanonical (by rw [uCountNat]; omega)
      (by rw [uCountNat]; omega) activeScan insideScan
  have vBytes : v.mem = s.mem := vMem.trans uBytes
  have vCursor : v.regs.r9 = ptr past := by
    rw [vRegs]; change u.regs.r9 + BitVec.ofNat 64 (16*rest.length) = _
    rw [uCursor, ptrAdd]
  have vStop : v.regs.rdx = merged.stop := by
    rw [vRegs]
    change extendStop u.mem rest.length u.regs.r9 u.regs.rdx = _
    rw [uBytes, uCursor, uStop]
    have getStop (i : Nat) (r : Interval) (row : rest[i]? = some r) :
        s.mem.readSize .q (ptr (index+1+i) + 8) = r.stop := by
      have hi := List.getElem?_eq_some_iff.mp row |>.choose
      exact congrArg (fun r : Interval => r.stop) (rowWord _ (by omega) r (restAt i r row))
    simpa only [merged, List.foldl_cons] using
      extendStop_fold s.mem ptr ptrNext (index+1) rest (hull req.incoming first) getStop
  have stopScan : v.regs.r9 = v.regs.r8 ∨ v.regs.rdx.toNat <
      (v.mem.readSize .q v.regs.r9).toNat := by
    have edge : v.regs.r8 = ptr count := by rw [vRegs]; exact uEdge
    rw [vCursor, edge, vBytes, vStop]
    by_cases exactEnd : past = count
    · exact .inl (by rw [exactEnd])
    · right
      have hi : past < count := by omega
      let r := entries[past]'(by omega)
      have row : entries[past]? = some r := List.getElem?_eq_getElem _
      have pos : (front ++ (first :: rest)).length = past := by
        simp only [index, past, List.length_append, List.length_cons]
        omega
      have rowTail := row
      rw [show entries = (front ++ (first :: rest)) ++ tail from listSplit,
        List.getElem?_append_right (by omega), pos, Nat.sub_self] at rowTail
      have word : s.mem.readSize .q (ptr past) = r.start :=
        congrArg (fun r : Interval => r.start) (rowWord _ hi r row)
      rw [word]
      exact after r (List.mem_of_getElem? rowTail)
  obtain ⟨w, dispatch, dispatchRun, dispatchLen, dispatchShape, wPc, wLive, wMem, wRegs⟩ :=
    overlap_dispatch l.code l.continuation v (vBytes.symm ▸ admitted.image) vPc vLive
      (bound _ (by decide +kernel)) (admitted.codeCanonical 227 (by decide +kernel))
  rw [if_pos stopScan] at wPc
  have wBytes : w.mem = s.mem := wMem.trans vBytes
  have wStart : w.regs.rsi = merged.start := by
    rw [wRegs, vRegs]
    change u.regs.rsi = _
    rw [uStart]
    have wf := loans.activeOrder supported fits
    change wellFormed entries at wf
    have headValid : first.start ≤ first.stop := wf.1 _ (List.mem_of_getElem? firstAt)
    have order := wf.2
    rw [show entries = _ from listSplit, List.append_assoc, List.pairwise_append] at order
    have middleOrder := order.2.1
    rw [List.pairwise_append, List.pairwise_cons] at middleOrder
    rw [← lower_hull]
    simpa only [merged, List.foldl_cons, lower] using
      (fold_hull_start_of_first req.incoming first rest headValid middleOrder.1.1).symm
  have wStop : w.regs.rdx = merged.stop := wRegs ▸ vStop
  have wStack : w.regs.rsp = s.regs.rsp := by rw [wRegs, vRegs, uRegs]; exact xStack
  have wList : w.regs.rdi = s.regs.rdi := by rw [wRegs, vRegs, uRegs]; exact xList
  have wFirst : w.regs.rcx = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat index) := by
    rw [wRegs, vRegs]; exact uFirst.trans (ptrEq _)
  have wCursor : w.regs.r9 = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat past) :=
    (wRegs ▸ vCursor).trans (ptrEq _)
  have wEdge : w.regs.r8 = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat count) := by
    rw [wRegs, vRegs]; exact uEdge.trans (ptrEq _)
  have wCount : w.regs.rax = BitVec.ofNat 64 (count+index+1-past) := by
    rw [wRegs, vRegs]
    change u.regs.rax - BitVec.ofNat 64 rest.length = _
    rw [uCount, show count+index+1-past = count-rest.length by dsimp [past]; omega]
    have k : rest.length ≤ count := by dsimp [past] at splitLen; omega
    bv_omega
  have wReturn : w.mem.readSize .q w.regs.rsp = l.continuation := by
    rw [wBytes, wStack]
    exact admitted.continuation
  obtain ⟨t, finish, finishRun, finishLen, finishShape, tPc, tLive, tSp, tStatus, tRegs, tBytes⟩ :=
    compact_finalize os load s w index past count loans (wBytes.symm ▸ admitted.image) wPc wLive
      admitted.codeCanonical admitted.continuationCanonical wReturn wStack wList nSmall
      ⟨indexPast, pastBound⟩ wFirst wCursor wEdge fitsList
  let splice : Splice := ⟨index, past, merged⟩
  have exactRef : exactSplice entries req.incoming = splice := by
    rw [exactSplit]
    simp [splice, past, index, merged, req, m, Nat.add_comm, Nat.add_left_comm]
  have choice : plan entries req = (0, some splice) := by
    unfold plan
    have valid : ¬ ((req.capacity ≠ 4 ∧ req.capacity ≠ 6) ∨ req.capacity < entries.length ∨
        req.incoming.stop < req.incoming.start) := by
      rw [listLen]
      rintro (h|h|h)
      · exact caps.elim h.1 h.2
      · exact Nat.not_lt_of_ge nFit h
      · exact ordered h
    rw [if_neg valid, exactRef, if_pos (.inl indexPast)]
  have referenceEq : result (registered os) load s = (0, splice.byteAfter m s.regs.rdi.toNat count) := by
    change reference m s.regs.rdi.toNat s.regs.rsi.toNat = _
    unfold reference
    rw [show plan entries req = _ from choice]
  have full := chain_join (chain_join (chain_join (chain_join headRun setupRun) scanRun) dispatchRun) finishRun
  refine ⟨t, _, full, ?_, ?_, tPc, ⟨tPc, by rwa [wStack] at tSp, tLive, ?_⟩, ?_, ?_⟩
  · simp only [List.length_append]
    have a : index ≤ 6 := by omega
    have b : rest.length ≤ 6 := by dsimp [past] at splitLen; omega
    omega
  · have edge : v.regs.r8 = ptr count := by rw [vRegs]; exact uEdge
    have isEnd : decide (v.regs.r9 = v.regs.r8) = decide (past = count) := by
      rw [vCursor, edge]
      by_cases h : past = count
      · simp [h]
      · have ne : ptr past ≠ ptr count := fun eq => h (ptrInject (by omega) (by omega) eq)
        simp [h, ne]
    rw [headShape, setupShape, scanShape, dispatchShape, finishShape, xFirst, uCursor, isEnd, vCursor]
    unfold exactOverlapTrace
    rw [show past-(index+1) = rest.length by dsimp [past]; omega]
    rfl
  · intro r hold
    rw [tRegs r hold, wRegs, vRegs, uRegs]
    have keep := xPres r hold
    rcases hold with h | h | h | h | h | h <;> subst r <;> exact keep
  · rw [referenceEq]
    exact tStatus
  · rw [referenceEq]
    change memoryBytes t.mem = splice.byteAfter m s.regs.rdi.toNat count
    rw [tBytes, wBytes, wStart, wStop, wCount, byteAfter_compact _ _ _ _ ⟨indexPast, pastBound⟩]
    have byte : UInt8.ofBitVec ((BitVec.ofNat 64 (count+index+1-past)).setWidth 8) =
        UInt8.ofNat (count+index+1-past) := by
      apply congrArg UInt8.ofBitVec
      apply BitVec.eq_of_toNat_eq
      simp
    rw [byte]
    rfl

/-- Covers every admitted overlap independently of its index and number of absorbed intervals. -/
theorem registered_exact_overlap (os : OS) (load : Load os.profile) (s : Cpu)
    (entered : Entered (registered os) load s)
    (capacity : RangesRemove.supportedCapacity
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (fits : RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat ≤
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (overlap :
      let splice := exactSplice (active (memoryBytes s.mem) s.regs.rdi.toNat)
        (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming
      splice.first < splice.past) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 256 ∧
      (let l := layout load s
       let m := memoryBytes s.mem
       let req := requestAt m l.request.toNat
       let splice := exactSplice (active m l.list.toNat) req.incoming
       trace = exactOverlapTrace l (BitVec.ofNat 64 req.capacity) splice.first splice.past
         (RangesRemove.count m l.list.toNat)) ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  let rows := active (memoryBytes s.mem) s.regs.rdi.toNat
  let incoming := (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming
  have orderedRows : wellFormed rows := entered.2.activeOrder capacity fits
  obtain ⟨front, mid, tail, split, splice, earlier, inside, chosen, after⟩ :=
    exactSplice_window rows incoming orderedRows
  cases mid with
  | nil =>
    change (exactSplice rows incoming).first < (exactSplice rows incoming).past at overlap
    rw [splice] at overlap
    simp at overlap
  | cons first rest =>
    obtain ⟨t, trace, run, len, shape, done, abi, status, bytes⟩ :=
      registered_overlap os load s front first rest tail entered capacity fits ordered split
        splice earlier inside (chosen first (by simp)) after
    refine ⟨t, trace, run, len, ?_, done, abi, status, bytes⟩
    change trace = exactOverlapTrace (layout load s) _ (exactSplice rows incoming).first
      (exactSplice rows incoming).past _
    rw [splice, shape]
    simp [Nat.add_comm, Nat.add_left_comm]

end Quic.RangesAdd.X86_64

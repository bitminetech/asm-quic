import Proofs.QuicStreamReadARM64TraceSpec

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

structure Cursor (base : Address) (k : Public) (written : Nat) (s : CPU) : Prop where
  pc : s.pc = site base 28
  arena : reg s 1 = k.arena
  extent : k.values.arenaExtent = (reg s 3).toNat + 16
  output : reg s 4 = address (destination k).base written
  count : written + (reg s 6).toNat = k.values.count

structure CursorStep (os : OS) (base resume : Address) (k : Public)
    (written : Nat) (s t : CPU) (copies : Nat) : Prop where
  ready : Ready base resume t
  cursor : Cursor base k (written + copies) t
  loans : LoopLoans os.profile k t
  frame : CoreFrame s t
  perm : t.mem.perm = s.mem.perm
  readable : ∀ a w, s.mem.canRead a w = true → t.mem.canRead a w = true
  remaining : (reg t 0).toNat = (reg s 0).toNat - (chunkLength s).toNat
  link : reg t 7 = chunkNext s
  skip : (reg t 5).toNat = (reg s 5).toNat - (chunkLength s).toNat
  copied : ∀ i < copies, t.mem.read8 (address (destination k).base (written + i)) =
    s.mem.read8 (address k.arena ((reg s 7).toNat + 16 + (reg s 5).toNat + i))
  unchanged : ∀ a, (∀ i < copies, a ≠ address (destination k).base (written + i)) →
    t.mem.read8 a = s.mem.read8 a

theorem cursorHeaderFits {base : Address} {k : Public} {written : Nat} {s : CPU}
    (cursor : Cursor base k written s) :
    headerFits k.values.arenaExtent (reg s 7).toNat ↔ HeaderChecks s := by
  unfold HeaderChecks
  rw [cursor.extent, maskCheck]
  change (0 < (reg s 7).toNat ∧ (reg s 7).toNat % 8 = 0 ∧
    (reg s 7).toNat + 16 ≤ (reg s 3).toNat + 16) ↔ _
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.le_def]
  change _ ↔ (reg s 7).toNat ≠ 0 ∧ _
  omega

theorem cursorChunkFits {base : Address} {k : Public} {written : Nat} {s : CPU}
    (cursor : Cursor base k written s) (hdr : HeaderChecks s) (next : Nat) :
    chunkFits k.values.arenaExtent (reg s 7).toNat (reg s 0).toNat
      ⟨next, (chunkLength s).toNat⟩ ↔ ChunkChecks s := by
  unfold ChunkChecks
  rw [cursor.extent]
  have bound := hdr.2.2
  simp only [ne_eq, ← BitVec.toNat_inj, BitVec.le_def, BitVec.toNat_sub_of_le bound]
  change (0 < (chunkLength s).toNat ∧ (chunkLength s).toNat ≤ (reg s 0).toNat ∧
    (reg s 7).toNat + 16 + (chunkLength s).toNat ≤ (reg s 3).toNat + 16) ↔
    (chunkLength s).toNat ≠ 0 ∧ (chunkLength s).toNat ≤ (reg s 3).toNat - (reg s 7).toNat ∧
    (chunkLength s).toNat ≤ (reg s 0).toNat
  change (reg s 7).toNat ≤ (reg s 3).toNat at bound
  omega

theorem headerPermissions {os : OS} {base : Address} {k : Public} {written : Nat} {s : CPU}
    (geometry : Geometry os.profile k) (cursor : Cursor base k written s)
    (loans : LoopLoans os.profile k s) (checks : HeaderChecks s) :
    s.mem.canRead (chunkAddress s) 8 = true ∧ s.mem.canRead (chunkAddress s + 8) 8 = true := by
  have loan : arenaRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have ⟨head, len⟩ := arenaHeader geometry ((cursorHeaderFits cursor).mpr checks)
  have addr : chunkAddress s = address k.arena (reg s 7).toNat := by
    unfold chunkAddress address
    rw [cursor.arena, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [addr]
  constructor
  · exact loans.read _ loan _ _ (Or.inl rfl) head
  · rw [show address k.arena (reg s 7).toNat + 8 = address k.arena ((reg s 7).toNat + 8) from
      address_add _ _ _]
    exact loans.read _ loan _ _ (Or.inl rfl) len

theorem cursorHeaderWalk {os : OS} {base resume : Address} {k : Public} {written : Nat} {s : CPU}
    (geometry : Geometry os.profile k) (cursor : Cursor base k written s)
    (loans : LoopLoans os.profile k s) (ready : Ready base resume s) :
    Walk base resume (headerTest base s).events s (headerTest base s).cpu := by
  apply headerWalk ready cursor.pc
  · intro link aligned bounds
    exact (headerPermissions geometry cursor loans ⟨link, aligned, bounds⟩).2
  · intro link aligned bounds
    exact (headerPermissions geometry cursor loans ⟨link, aligned, bounds⟩).1

theorem headerEventsMatch {k : Public} {written : Nat} {s : CPU}
    (cursor : Cursor k.entry k written s) :
    (headerTest k.entry s).events =
      headerEventsOf k (reg s 7).toNat (reg s 0).toNat (chunkLength s).toNat := by
  have linkZero : reg s 7 = 0#64 ↔ (reg s 7).toNat = 0 := BitVec.toNat_inj.symm
  have lenZero : chunkLength s = 0#64 ↔ (chunkLength s).toNat = 0 := BitVec.toNat_inj.symm
  have fit : reg s 3 < reg s 7 ↔ k.values.arenaExtent < (reg s 7).toNat + 16 := by
    rw [cursor.extent, BitVec.lt_def]
    omega
  have addr : address k.arena (reg s 7).toNat = chunkAddress s := by
    unfold address chunkAddress
    rw [cursor.arena, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have addrLen : address k.arena ((reg s 7).toNat + 8) = chunkAddress s + 8 := by
    rw [← address_add, addr]
    rfl
  unfold headerEventsOf
  simp only [headerTest]
  simp only [linkZero]
  split
  · rfl
  simp only [show (reg s 7 &&& 7#64 ≠ 0#64) ↔ (reg s 7).toNat % 8 ≠ 0 from not_congr (maskCheck _)]
  split
  · rfl
  simp only [fit]
  split
  · rfl
  rename_i room
  have bound : reg s 7 ≤ reg s 3 := by
    change (reg s 7).toNat ≤ (reg s 3).toNat
    rw [cursor.extent] at room
    omega
  have total : reg s 3 - reg s 7 < chunkLength s ↔
      k.values.arenaExtent < (reg s 7).toNat + 16 + (chunkLength s).toNat := by
    rw [cursor.extent, BitVec.lt_def, BitVec.toNat_sub_of_le bound]
    change (reg s 7).toNat ≤ (reg s 3).toNat at bound
    omega
  rw [addrLen, addr]
  have lenEq : s.mem.read64 (reg s 1 + reg s 7 + 8) = 0#64 ↔
      (chunkLength s).toNat = 0 := lenZero
  simp only [lenEq]
  split
  · rfl
  simp only [show (reg s 3 - reg s 7 < s.mem.read64 (reg s 1 + reg s 7 + 8)) ↔ _ from total]
  split
  · rfl
  simp only [show (reg s 0 < s.mem.read64 (reg s 1 + reg s 7 + 8)) ↔
      (reg s 0).toNat < (chunkLength s).toNat from Iff.rfl]
  split <;> rfl

theorem selectionEventsMatch (base : Address) (s : CPU) :
    selectionTrace base s = selectionEventsOf base (reg s 5).toNat (reg s 2).toNat (reg s 6).toNat := by
  unfold selectionTrace selectionEventsOf
  simp only [BitVec.le_def, show reg s 6 = 0#64 ↔ (reg s 6).toNat = 0 from BitVec.toNat_inj.symm]

theorem headerEvents {os : OS} {k : Public} {written : Nat} {s : CPU}
    (geometry : Geometry os.profile k) (cursor : Cursor k.entry k written s) :
    Events os k (headerTest k.entry s).events ∧ (headerTest k.entry s).events.length ≤ 13 := by
  have loan : arenaRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have validReads (h : HeaderChecks s) :
      Safe os.profile k (readAt k.entry 34 (reg s 1 + reg s 7 + 8)) ∧
      Safe os.profile k (readAt k.entry 40 (reg s 1 + reg s 7)) := by
    have ⟨next,len⟩ := arenaHeader geometry ((cursorHeaderFits cursor).mpr h)
    have baseEq : address k.arena (reg s 7).toNat = reg s 1 + reg s 7 := by
      unfold address
      rw [cursor.arena, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [baseEq] at next
    have lenEq : address k.arena ((reg s 7).toNat + 8) = reg s 1 + reg s 7 + 8 := by
      rw [← address_add, baseEq]
      rfl
    rw [lenEq] at len
    exact ⟨safeReadAt geometry (by decide) loan len, safeReadAt geometry (by decide) loan next⟩
  simp only [headerTest]
  split
  · exact ⟨safeIdleTrace geometry (is := [28]) (by simp), show 1 ≤ 13 by decide⟩
  rename_i nil
  split
  · simp only [Events, List.forall_mem_cons, List.length_cons, List.length_nil]
    repeat' first | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx
  rename_i badMask
  split
  · simp only [Events, List.forall_mem_cons, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    repeat' first | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx
  rename_i badLink
  have ⟨readLen, readNext⟩ := validReads ⟨nil, Classical.not_not.mp badMask, BitVec.not_lt.mp badLink⟩
  split <;> try split <;> try split
  all_goals
    simp only [Events, List.forall_mem_cons, List.length_cons, List.length_nil, List.cons_append, List.nil_append]
    repeat' first | assumption | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx

theorem resetReadOnly (base : Address) (s : CPU) : ReadOnly s (resetSkip base s) :=
  (ReadOnly.put _ _ _ _ _ (by decide)).trans (ReadOnly.advanceTo _ _ _)

theorem readonlyCursorStep {os : OS} {base resume : Address} {k : Public}
    {written : Nat} {s t : CPU} (cursor : Cursor base k written s)
    (loans : LoopLoans os.profile k s) (ready : Ready base resume s)
    (preserves : ReadOnly s t) (pc : t.pc = site base 28)
    (arena : reg t 1 = reg s 1) (bound : reg t 3 = reg s 3)
    (dst : reg t 4 = reg s 4) (count : reg t 6 = reg s 6)
    (remaining : (reg t 0).toNat = (reg s 0).toNat - (chunkLength s).toNat)
    (link : reg t 7 = chunkNext s)
    (skip : (reg t 5).toNat = (reg s 5).toNat - (chunkLength s).toNat) :
    CursorStep os base resume k written s t 0 := by
  refine ⟨preserves.ready ready, ?_, loans.readOnly preserves, preserves.core,
    congrArg (·.perm) preserves.memory, (by rw [preserves.memory]; exact fun _ _ r => r), remaining, link, skip, ?_, ?_⟩
  · simpa [arena, bound, dst, count] using
      (show Cursor base k written t from ⟨pc, arena.trans cursor.arena,
        cursor.extent.trans (congrArg (·.toNat + 16) bound.symm),
        dst.trans cursor.output, by rw [count]; exact cursor.count⟩)
  · intro i hi
    omega
  · intro a _
    rw [preserves.memory]

def checkedEventsOf (k : Public) (link remaining len skip count written : Nat) : List Access :=
  headerEventsOf k link remaining len ++ selectionEventsOf k.entry skip len count ++
    copyEventsOf k link len skip count written

theorem validCursorStep {os : OS} {base resume : Address} {k : Public} {written : Nat} {s : CPU}
    (geometry : Geometry os.profile k) (fits : destinationFits k.values) (baseEq : base = k.entry)
    (cursor : Cursor base k written s) (loans : LoopLoans os.profile k s)
    (ready : Ready base resume s) (hdr : HeaderChecks s) (chunk : ChunkChecks s)
    (skipWhenEmpty : reg s 6 = 0#64 → reg s 5 = 0#64) :
    let copies := min (reg s 6).toNat ((chunkLength s).toNat - (reg s 5).toNat)
    ∃ es t, Walk base resume es s t ∧ CursorStep os base resume k written s t copies ∧
      Events os k es ∧ es.length ≤ 24 + 8 * copies ∧
      es = checkedEventsOf k (reg s 7).toNat (reg s 0).toNat (chunkLength s).toNat
        (reg s 5).toNat (reg s 6).toNat written := by
  let mid := (headerTest base s).cpu
  let selection := selected base mid
  let copies := min (reg s 6).toNat ((chunkLength s).toNat - (reg s 5).toNat)
  change ∃ es t, Walk base resume es s t ∧ CursorStep os base resume k written s t copies ∧
    Events os k es ∧ es.length ≤ 24 + 8 * copies ∧
    es = checkedEventsOf k (reg s 7).toNat (reg s 0).toNat (chunkLength s).toNat
      (reg s 5).toNat (reg s 6).toNat written
  have header := cursorHeaderWalk geometry cursor loans ready
  obtain ⟨_, pc, remaining, arena, len, bound, dst, skip, count, next, src⟩ :=
    headerContinue base s hdr chunk
  have headerFrame : ReadOnly s mid := headerReadOnly _ _
  have selectFrame : ReadOnly mid selection := selectReadOnly _ _
  have initialFrame := headerFrame.trans selectFrame
  have select := selectWalk (headerFrame.ready ready) pc
  have begin := header.append select
  have headTrace : (headerTest base s).events =
      headerEventsOf k (reg s 7).toNat (reg s 0).toNat (chunkLength s).toNat := by
    rw [baseEq]
    exact headerEventsMatch (baseEq ▸ cursor)
  have selectTrace : selectionTrace base mid =
      selectionEventsOf k.entry (reg s 5).toNat (chunkLength s).toNat (reg s 6).toNat := by
    rw [selectionEventsMatch, baseEq, skip, len, count]
  obtain ⟨headEvents, headBound⟩ := headerEvents geometry (baseEq ▸ cursor)
  replace headEvents : Events os k (headerTest base s).events := by rwa [baseEq]
  replace headBound : (headerTest base s).events.length ≤ 13 := by rwa [baseEq]
  obtain ⟨selEvents, selBound⟩ := selectionEvents geometry mid
  replace selEvents : Events os k (selectionTrace base mid) := by rwa [baseEq]
  replace selBound : (selectionTrace base mid).length ≤ 6 := by rwa [baseEq]
  have shortBound : ((headerTest base s).events ++ selectionTrace base mid).length ≤ 24 := by
    rw [List.length_append]
    omega
  have rem : (reg mid 0).toNat = (reg s 0).toNat - (chunkLength s).toNat := by
    rw [remaining, BitVec.toNat_sub_of_le chunk.2.2]
  by_cases dropped : reg mid 2 ≤ reg mid 5
  · obtain ⟨spc, sskip, keep⟩ := selectSkip _ _ dropped
    have droppedNat : (chunkLength s).toNat ≤ (reg s 5).toNat := by
      change (reg mid 2).toNat ≤ (reg mid 5).toNat at dropped
      rwa [len, skip] at dropped
    have noCopies : copies = 0 := by
      unfold copies
      omega
    rw [noCopies]
    refine ⟨_, selection, begin, readonlyCursorStep cursor loans ready initialFrame spc ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      headEvents.append selEvents, by simpa using shortBound, ?_⟩
    · exact (keep 1 (by decide)).trans arena
    · exact (keep 3 (by decide)).trans bound
    · exact (keep 4 (by decide)).trans dst
    · exact (keep 6 (by decide)).trans count
    · exact (congrArg BitVec.toNat (keep 0 (by decide))).trans rem
    · exact (keep 7 (by decide)).trans next
    · rw [sskip, BitVec.toNat_sub_of_le dropped, skip, len]
    · unfold checkedEventsOf copyEventsOf
      rw [if_pos (Or.inl droppedNat), List.append_nil, headTrace, selectTrace]
  have staying : reg mid 5 < reg mid 2 := BitVec.not_le.mp dropped
  have stayingNat : (reg s 5).toNat < (chunkLength s).toNat := by
    change (reg mid 5).toNat < (reg mid 2).toNat at staying
    rwa [skip, len] at staying
  by_cases empty : reg mid 6 = 0#64
  · obtain ⟨spc, keep⟩ := selectDone _ _ staying empty
    have noCopies : copies = 0 := by
      unfold copies
      rw [← count, empty]
      rfl
    rw [noCopies]
    refine ⟨_, selection, begin, readonlyCursorStep cursor loans ready initialFrame spc ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      headEvents.append selEvents, by simpa using shortBound, ?_⟩
    · exact (keep 1).trans arena
    · exact (keep 3).trans bound
    · exact (keep 4).trans dst
    · exact (keep 6).trans count
    · exact (congrArg BitVec.toNat (keep 0)).trans rem
    · exact (keep 7).trans next
    · rw [keep 5, skip]
      have noSkip : (reg s 5).toNat = 0 :=
        congrArg BitVec.toNat (skipWhenEmpty (count.symm.trans empty))
      omega

    · unfold checkedEventsOf copyEventsOf
      have zero : (reg s 6).toNat = 0 := congrArg BitVec.toNat (count.symm.trans empty)
      rw [if_pos (Or.inr zero), List.append_nil, headTrace, selectTrace]
  obtain ⟨spc, sourcePtr, sliceLen, keep⟩ := selectCopy _ _ staying empty
  have curRemaining := keep 6 (by decide) (by decide)
  have curDst := (keep 4 (by decide) (by decide)).trans (dst.trans cursor.output)
  have copyCount : copies = min (reg selection 6).toNat (reg selection 2).toNat := by
    unfold copies
    rw [curRemaining, count, sliceLen, BitVec.toNat_sub_of_le (BitVec.le_of_lt staying), len, skip]
  have copiesPos : copies ≠ 0 := by
    have words : reg s 6 ≠ 0#64 := fun zero => empty (count.trans zero)
    have bytes : (reg s 6).toNat ≠ 0 := fun zero => words (BitVec.eq_of_toNat_eq zero)
    unfold copies
    omega
  let start := (reg s 7).toNat + 16 + (reg s 5).toNat
  have actualSrc : reg selection 10 = address k.arena start := by
    rw [sourcePtr, src, skip]
    unfold chunkAddress start
    rw [cursor.arena, ← address_add, ← address_add]
    simp only [address, BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl
  have win : CopyRange k selection start written copies := by
    refine ⟨actualSrc, curDst, ?_, ?_⟩
    · have physical := ((cursorChunkFits cursor hdr 0).mpr chunk).2.2
      unfold copies start
      change (reg s 7).toNat + 16 + (chunkLength s).toNat ≤ k.values.arenaExtent at physical
      omega
    · have total := cursor.count
      unfold copies
      omega
  have grant := rangeLoan geometry fits baseEq (loans.readOnly initialFrame)
    (initialFrame.ready ready) (by simpa only [if_neg copiesPos] using spc) copyCount win
  obtain ⟨copied, bytesWalk, copiedResult⟩ := copySegment grant
  let out := resetSkip base copied
  have reset := resetSkipWalk copiedResult.ready copiedResult.pc
  have exported : ReadOnly copied out := resetReadOnly _ _
  have outReg (r : BitVec 5) (away : r ≠ (5 : BitVec 5)) :
      reg out r = reg copied r := by
    unfold out resetSkip
    rw [reg_advanceTo, reg_put_other away]
  have outerReg (r : BitVec 5) (two : r ≠ 2#5) (four : r ≠ 4#5) (five : r ≠ 5#5)
      (six : r ≠ 6#5) (nine : r ≠ 9#5) (ten : r ≠ 10#5) :
      reg out r = reg mid r := by
    exact (outReg r five).trans ((copiedResult.preserved r two four six nine ten).trans (keep r two ten))
  obtain ⟨copyEvents, copyBound⟩ := copyTraceSafe geometry fits start written copies (reg selection 6).toNat
    win.source win.destination
  replace copyEvents : Events os k (copyTrace base (reg selection 10) (reg selection 4)
      (reg selection 6).toNat copies) := by rwa [baseEq, actualSrc, curDst]
  replace copyBound : (copyTrace base (reg selection 10) (reg selection 4)
      (reg selection 6).toNat copies).length ≤ 8 * copies := by rwa [baseEq, actualSrc, curDst]
  have resetEvents : Events os k [idle base 55, idle base 56] := by
    rw [baseEq]
    exact safeIdleTrace geometry (is := [55,56]) (by simp)
  refine ⟨_, out, begin.append (bytesWalk.append reset), ⟨exported.ready copiedResult.ready, ?_,
    (LoopLoans.afterCopy (loans.readOnly initialFrame) copiedResult).readOnly exported,
    (initialFrame.core.trans copiedResult.frame).trans exported.core,
    (congrArg (·.perm) exported.memory).trans (copiedResult.permiss.trans (congrArg (·.perm) initialFrame.memory)),
    (by rw [exported.memory, ← initialFrame.memory]; exact copiedResult.readable),
    ?_, ?_, ?_, ?_, ?_⟩, (headEvents.append selEvents).append (copyEvents.append resetEvents), ?_, ?_⟩
  · refine ⟨rfl, (outerReg 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (arena.trans cursor.arena), ?_, ?_, ?_⟩
    · rw [outerReg 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), bound]
      exact cursor.extent
    · rw [outReg 4 (by decide), copiedResult.dst, curDst, address_add]
    · rw [outReg 6 (by decide)]
      have countTotal := copiedResult.count
      rw [curRemaining, count] at countTotal
      have total := cursor.count
      omega
  · rw [outerReg 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact rem
  · rw [outerReg 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), next]
  · have skipReset : reg out 5 = 0#64 := by
      unfold out resetSkip
      rw [reg_advanceTo]
      exact reg_put (by decide)
    rw [skipReset]
    change 0 = _
    omega
  · intro i hi
    rw [exported.memory, ← address_add, ← curDst, copiedResult.bytes i hi, initialFrame.memory,
      actualSrc, address_add]
  · intro a unchanged
    rw [exported.memory, copiedResult.untouched _ (fun i hi => ?_), initialFrame.memory]
    rw [curDst, address_add]
    exact unchanged _ hi
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

  · unfold checkedEventsOf copyEventsOf
    have no : ¬ ((chunkLength s).toNat ≤ (reg s 5).toNat ∨ (reg s 6).toNat = 0) := by
      intro bad
      rcases bad with b | b
      · omega
      · exact empty (count.trans (BitVec.eq_of_toNat_eq b))
    rw [if_neg no, headTrace, selectTrace, actualSrc, curDst, baseEq, curRemaining, count]

end Quic.StreamRead.ARM64

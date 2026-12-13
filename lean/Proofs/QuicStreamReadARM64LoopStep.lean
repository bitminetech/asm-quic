import Proofs.QuicStreamReadARM64ChunkCopy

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
    congrArg (·.perm) preserves.memory, remaining, link, skip, ?_, ?_⟩
  · simpa [arena, bound, dst, count] using
      (show Cursor base k written t from ⟨pc, arena.trans cursor.arena,
        cursor.extent.trans (congrArg (·.toNat + 16) bound.symm),
        dst.trans cursor.output, by rw [count]; exact cursor.count⟩)
  · intro i hi
    omega
  · intro a _
    rw [preserves.memory]

theorem validCursorStep {os : OS} {base resume : Address} {k : Public} {written : Nat} {s : CPU}
    (geometry : Geometry os.profile k) (fits : destinationFits k.values) (baseEq : base = k.entry)
    (cursor : Cursor base k written s) (loans : LoopLoans os.profile k s)
    (ready : Ready base resume s) (hdr : HeaderChecks s) (chunk : ChunkChecks s)
    (skipWhenEmpty : reg s 6 = 0#64 → reg s 5 = 0#64) :
    let copies := min (reg s 6).toNat ((chunkLength s).toNat - (reg s 5).toNat)
    ∃ es t, Walk base resume es s t ∧ CursorStep os base resume k written s t copies := by
  let mid := (headerTest base s).cpu
  let selection := selected base mid
  let copies := min (reg s 6).toNat ((chunkLength s).toNat - (reg s 5).toNat)
  change ∃ es t, Walk base resume es s t ∧ CursorStep os base resume k written s t copies
  have header := cursorHeaderWalk geometry cursor loans ready
  obtain ⟨_, pc, remaining, arena, len, bound, dst, skip, count, next, src⟩ :=
    headerContinue base s hdr chunk
  have headerFrame : ReadOnly s mid := headerReadOnly _ _
  have selectFrame : ReadOnly mid selection := selectReadOnly _ _
  have initialFrame := headerFrame.trans selectFrame
  have select := selectWalk (headerFrame.ready ready) pc
  have begin := header.append select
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
    refine ⟨_, selection, begin, readonlyCursorStep cursor loans ready initialFrame spc ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact (keep 1 (by decide)).trans arena
    · exact (keep 3 (by decide)).trans bound
    · exact (keep 4 (by decide)).trans dst
    · exact (keep 6 (by decide)).trans count
    · exact (congrArg BitVec.toNat (keep 0 (by decide))).trans rem
    · exact (keep 7 (by decide)).trans next
    · rw [sskip, BitVec.toNat_sub_of_le dropped, skip, len]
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
    refine ⟨_, selection, begin, readonlyCursorStep cursor loans ready initialFrame spc ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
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
  refine ⟨_, out, begin.append (bytesWalk.append reset), exported.ready copiedResult.ready, ?_,
    (LoopLoans.afterCopy (loans.readOnly initialFrame) copiedResult).readOnly exported,
    (initialFrame.core.trans copiedResult.frame).trans exported.core,
    (congrArg (·.perm) exported.memory).trans (copiedResult.permiss.trans (congrArg (·.perm) initialFrame.memory)),
    ?_, ?_, ?_, ?_, ?_⟩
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

end Quic.StreamRead.ARM64

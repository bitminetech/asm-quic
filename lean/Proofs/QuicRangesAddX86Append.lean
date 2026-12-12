import Proofs.QuicRangesAddX86Invalid

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)

private theorem valid_offset (r : Region) (valid : r.Valid) (i : Nat) (inside : i < r.size) :
    (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
  have limit : r.base.toNat + r.size ≤ 2 ^ 64 := valid
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : r.base.toNat + i < 2^64)]

private theorem byte_in_region (r : Region) (valid : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  simp only [Region.Contains, valid_offset r valid i inside]
  omega

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 5000 in
/-- The actual success stores preserve linked text and the return slot in separate loans. -/
theorem finalize_in_loan (os : OS) (load : Load os.profile) (entry s : Cpu) (index : Nat)
    (loans : Loans os.profile image (memoryBytes entry.mem) (layout load entry))
    (loaded : HasImage load.actualEntry s.mem)
    (pc : s.rip = address load.actualEntry 274) (live : s.ms = none)
    (targetCanonical : canonical (layout load entry).continuation = true)
    (saved : s.mem.readSize .q s.regs.rsp = (layout load entry).continuation)
    (stack : s.regs.rsp = entry.regs.rsp) (list : s.regs.rdi = entry.regs.rdi)
    (slot : s.regs.rcx = BitVec.ofNat 64 (RangesRemove.slotAddress entry.regs.rdi.toNat index))
    (slotFits : 8 + 16 * index + 16 ≤ (listLoan (memoryBytes entry.mem) (layout load entry)).size) :
    let first := RangesRemove.slotAddress entry.regs.rdi.toNat index
    let m1 := s.mem.writeSize .q (BitVec.ofNat 64 first) s.regs.rsi
    let m2 := m1.writeSize .q (BitVec.ofNat 64 (first + 8)) s.regs.rdx
    let m3 := m2.writeSize .b s.regs.rdi s.regs.rax
    ∃ t trace, Chain (transition load.actualEntry (layout load entry).continuation) s trace t ∧
      trace.length = 5 ∧ trace = successTrace load.actualEntry entry.regs.rdi (BitVec.ofNat 64 first) entry.regs.rsp ∧
      t.rip = (layout load entry).continuation ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.mem = m3 ∧ t.regs.rax = 0 ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) := by
  let l := layout load entry
  let rows := listLoan (memoryBytes entry.mem) l
  let code := codeLoan l image
  let stackRegion := stackLoan l os.profile
  let first := RangesRemove.slotAddress entry.regs.rdi.toNat index
  let m1 := s.mem.writeSize .q (BitVec.ofNat 64 first) s.regs.rsi
  let m2 := m1.writeSize .q (BitVec.ofNat 64 (first + 8)) s.regs.rdx
  let m3 := m2.writeSize .b s.regs.rdi s.regs.rax
  have extent : entry.regs.rdi.toNat + rows.size ≤ 2^64 := loans.list
  have firstFits : first + 16 ≤ 2 ^ 64 := by
    change 8 + 16 * index + 16 ≤ rows.size at slotFits
    simp [first, RangesRemove.slotAddress]
    omega
  have inverseStack : stackRegion.base = s.regs.rsp := stack.symm
  have spWidth : os.profile.stack = 8 := by cases os <;> rfl
  have unchanged1 (q : Val) (outside : ¬ rows.Contains q) :
      memoryBytes m1 q.toNat = memoryBytes s.mem q.toNat := by
    rw [show m1 = s.mem.writeSize .q (BitVec.ofNat 64 first) s.regs.rsi from rfl,
      writeWord_machine _ _ _ (by omega)]
    dsimp only
    rw [if_neg]
    intro hit
    apply outside
    change entry.regs.rdi.toNat ≤ q.toNat ∧ q.toNat < entry.regs.rdi.toNat + rows.size
    change 8 + 16 * index + 16 ≤ rows.size at slotFits
    simp only [first, RangesRemove.slotAddress] at hit
    omega
  have unchanged2 (q : Val) (outside : ¬ rows.Contains q) :
      memoryBytes m2 q.toNat = memoryBytes s.mem q.toNat := by
    rw [show m2 = m1.writeSize .q (BitVec.ofNat 64 (first + 8)) s.regs.rdx from rfl,
      writeWord_machine _ _ _ (by omega)]
    dsimp only
    rw [if_neg]
    · exact unchanged1 q outside
    · intro hit
      apply outside
      change entry.regs.rdi.toNat ≤ q.toNat ∧ q.toNat < entry.regs.rdi.toNat + rows.size
      change 8 + 16 * index + 16 ≤ rows.size at slotFits
      simp only [first, RangesRemove.slotAddress] at hit
      omega
  have unchanged3 (q : Val) (outside : ¬ rows.Contains q) :
      memoryBytes m3 q.toNat = memoryBytes s.mem q.toNat := by
    rw [show m3 = m2.writeSize .b s.regs.rdi s.regs.rax from rfl,
      ← show BitVec.ofNat 64 s.regs.rdi.toNat = s.regs.rdi by simp,
      writeByte_machine _ _ _ s.regs.rdi.isLt]
    dsimp only
    rw [if_neg]
    · exact unchanged2 q outside
    · intro hit
      apply outside
      change entry.regs.rdi.toNat ≤ q.toNat ∧ q.toNat < entry.regs.rdi.toNat + rows.size
      change 8 + 16 * index + 16 ≤ rows.size at slotFits
      rw [hit, list]
      omega
  have outsideCode (i : Nat) (hi : i < image.length) :
      ¬ rows.Contains (address load.actualEntry i) := by
    intro inside
    have codeHas := byte_in_region code loans.code i hi
    exact loans.listCode _ inside codeHas
  have image1 : HasImage load.actualEntry m1 :=
    image_of_bytes loaded (fun i hi => unchanged1 _ (outsideCode i hi))
  have image2 : HasImage load.actualEntry m2 :=
    image_of_bytes loaded (fun i hi => unchanged2 _ (outsideCode i hi))
  have image3 : HasImage load.actualEntry m3 :=
    image_of_bytes loaded (fun i hi => unchanged3 _ (outsideCode i hi))
  have saved3 : m3.readSize .q s.regs.rsp = l.continuation := by
    rw [← saved]
    apply readSize_of_bytes
    intro i hi
    apply unchanged3
    intro inside
    have stackHas := byte_in_region stackRegion loans.stack i (by
      change i < os.profile.stack
      rw [spWidth]
      exact hi)
    rw [inverseStack] at stackHas
    exact loans.listStack _ inside stackHas
  have apart : ∀ off ∈ ([274, 277, 281, 283, 285] : List Nat),
      address load.actualEntry off ≠ l.continuation := by
    intro off member
    apply offset_apart os load entry loans off
    simp at member
    omega
  have slotEnd : s.regs.rcx + 8 = BitVec.ofNat 64 (first + 8) := by
    rw [slot, BitVec.ofNat_add]
    rfl
  have w1 : s.mem.writeSize .q s.regs.rcx s.regs.rsi = m1 :=
    congrArg (fun addr => s.mem.writeSize .q addr s.regs.rsi) slot
  have w2 : (s.mem.writeSize .q s.regs.rcx s.regs.rsi).writeSize .q (s.regs.rcx + 8) s.regs.rdx = m2 := by
    rw [w1, slotEnd]
  have w3 : ((s.mem.writeSize .q s.regs.rcx s.regs.rsi).writeSize .q
      (s.regs.rcx + 8) s.regs.rdx).writeSize .b s.regs.rdi s.regs.rax = m3 := by
    rw [w2]
  have loaded1 : HasImage load.actualEntry (s.mem.writeSize .q s.regs.rcx s.regs.rsi) := by
    rw [w1]
    exact image1
  have loaded2 : HasImage load.actualEntry
      ((s.mem.writeSize .q s.regs.rcx s.regs.rsi).writeSize .q (s.regs.rcx + 8) s.regs.rdx) := by
    rw [w2]
    exact image2
  let raw2 := (s.mem.writeSize .q s.regs.rcx s.regs.rsi).writeSize .q (s.regs.rcx + 8) s.regs.rdx
  have loaded3 : HasImage load.actualEntry (raw2.writeSize .b s.regs.rdi s.regs.rax) := by
    unfold raw2
    rw [w3]
    exact image3
  have slotSaved : (raw2.writeSize .b s.regs.rdi s.regs.rax).readSize .q s.regs.rsp =
      l.continuation := by
    unfold raw2
    rw [w3]
    exact saved3
  obtain ⟨t, trace, run, len, shape, atReturn, running, sp, mem, status, regs⟩ :=
    finalize_success load.actualEntry l.continuation s pc live apart targetCanonical loaded
      loaded1 loaded2 loaded3 slotSaved
  refine ⟨t, trace, run, len, ?_, atReturn, running, sp, mem.trans w3, status, regs⟩
  rw [shape, list, slot, stack]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 5000 in
/-- The full registered append path matches reference bytes and returns with the ABI intact. -/
theorem registered_append (os : OS) (load : Load os.profile) (s : Cpu)
    (entered : Entered (registered os) load s)
    (supported : RangesRemove.supportedCapacity (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (fits : RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (earlier : ∀ r ∈ active (memoryBytes s.mem) s.regs.rdi.toNat,
      r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 61 ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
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
  have room : (entryCount s).toNat < cap.toNat := by
    change count < req.capacity at fits
    rw [countWord, requestWord] at fits
    exact fits
  have supportedWord : cap = 4 ∨ cap = 6 := by
    change req.capacity = 4 ∨ req.capacity = 6 at supported
    rw [requestWord] at supported
    exact supported.imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq
  have countSmall : count < 6 := by
    have small : req.capacity ≤ 6 := by
      rw [requestWord]
      change cap.toNat ≤ 6
      rcases supportedWord with h | h <;> rw [h] <;> decide
    exact Nat.lt_of_lt_of_le fits small
  have order : (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (s.regs.rsi + 8)).toNat := by
    change ¬ req.incoming.stop < req.incoming.start at ordered
    rw [requestWord] at ordered
    exact Nat.le_of_not_gt ordered
  let rows := listLoan m l
  have listSize : rows.size = RangesRemove.listSize req.capacity := by
    change (listLoan m l).size = _
    unfold listLoan listBytes
    dsimp only [l, layout]
    rw [if_pos (show req.capacity = 4 ∨ req.capacity = 6 from supported)]
  have footprint : 8 + 16 * count + 16 ≤ rows.size := by
    rw [listSize, RangesRemove.listSize]
    change count < req.capacity at fits
    omega
  have extent : s.regs.rdi.toNat + rows.size ≤ 2 ^ 64 := loans.list
  have countEnd : RangesRemove.slotAddress s.regs.rdi.toNat count + 16 ≤ 2^64 := by
    unfold RangesRemove.slotAddress
    omega
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address load.actualEntry off ≠ l.continuation :=
    fun off member => offset_apart os load s loans off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have branch (xs : List Nat) (checked : xs.all (· ∈ offsets) = true) :
      ∀ off ∈ xs, canonical (address load.actualEntry off) = true :=
    fun off member => admitted.codeCanonical off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  obtain ⟨u, setupTrace, setup, suLen, _, uPc, uLive, uMem, uRegs⟩ :=
    enter_valid l.code l.continuation s admitted.image admitted.pc admitted.live
      (offset_apart os load s loans) admitted.codeCanonical supportedWord (Nat.le_of_lt room) order
  let ptr (i : Nat) := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
  have ptrEq (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat i) := by
    simp [ptr, RangesRemove.slotAddress, BitVec.ofNat_add, BitVec.add_assoc]
  have ptrNe (i : Nat) (hi : i < count) : ptr i ≠ ptr count := by
    intro eq
    rw [ptrEq, ptrEq] at eq
    have num := congrArg BitVec.toNat eq
    have hiFits : RangesRemove.slotAddress s.regs.rdi.toNat i < 2^64 := by
      simp only [RangesRemove.slotAddress] at countEnd ⊢
      omega
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiFits,
      Nat.mod_eq_of_lt (by omega : RangesRemove.slotAddress s.regs.rdi.toNat count < 2^64)] at num
    simp only [RangesRemove.slotAddress] at num
    omega
  have inList (i : Nat) (hi : i < count) : u.regs.rcx + BitVec.ofNat 64 (16 * i) ≠ u.regs.r8 := by
    rw [uRegs, ← countWord]
    exact ptrNe i hi
  have beforeIndex (i : Nat) (hi : i < count) :
      (u.mem.readSize .q (u.regs.rcx + BitVec.ofNat 64 (16 * i) + 8)).toNat < u.regs.rsi.toNat := by
    rw [uRegs, uMem]
    let atSlot := RangesRemove.slotAddress s.regs.rdi.toNat i
    let row := entryAt m atSlot
    have activeRow : row ∈ active m s.regs.rdi.toNat := by
      apply List.mem_map.mpr
      exact ⟨i, List.mem_range.mpr hi, rfl⟩
    have earlierRow := earlier row activeRow
    change row.stop < req.incoming.start at earlierRow
    rw [requestWord] at earlierRow
    have rowFits : atSlot + 16 ≤ 2^64 := by
      simp only [RangesRemove.slotAddress, atSlot] at countEnd ⊢
      omega
    have eq := entryAt_machine s.mem atSlot rowFits
    change row = _ at eq
    rw [eq] at earlierRow
    change (s.mem.readSize .q (ptr i + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat
    rw [ptrEq]
    exact earlierRow
  obtain ⟨v, scanned, advance, scanLen, _, vPc, vLive, vMem, vRegs⟩ :=
    scan_prefix l.code l.continuation u count (uMem.symm ▸ admitted.image) uPc uLive
      (bound _ (by decide +kernel)) (admitted.codeCanonical 62 (by decide +kernel)) inList beforeIndex
  have vMem' := vMem.trans uMem
  have atEnd : v.regs.rcx = v.regs.r8 := by rw [vRegs, uRegs, countWord]
  obtain ⟨w, selected, select, selLen, _, wPc, wLive, wMem, wRegs⟩ :=
    scan_stop l.code l.continuation v (vMem'.symm ▸ admitted.image) (vPc.trans uPc) vLive
      (bound _ (by decide +kernel)) (branch _ (by decide +kernel)) (.inl atEnd)
  rw [if_pos atEnd] at wPc
  have wMem' := wMem.trans vMem'
  have wRoom : w.regs.rax ≠ w.regs.r9 := by
    rw [wRegs, vRegs, uRegs]
    exact fun eq => Nat.ne_of_lt room (congrArg BitVec.toNat eq)
  have wSmall : w.regs.rax.toNat < 6 := by
    rw [wRegs, vRegs, uRegs]
    exact countWord ▸ countSmall
  have wEnd : w.regs.rcx = w.regs.r8 := by rwa [wRegs]
  obtain ⟨x, appended, append, alen, xPc, xLive, xMem, xRegs⟩ :=
    append_without_shift l.code l.continuation w (wMem'.symm ▸ admitted.image) wPc wLive
      (bound _ (by decide +kernel)) (admitted.codeCanonical 274 (by decide +kernel)) wRoom wSmall wEnd
  have xMem' := xMem.trans wMem'
  have xStack : x.regs.rsp = s.regs.rsp := by rw [xRegs, wRegs, vRegs, uRegs]
  have xList : x.regs.rdi = s.regs.rdi := by rw [xRegs, wRegs, vRegs, uRegs]
  have xSlot : x.regs.rcx = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat count) := by
    rw [xRegs, wRegs, vRegs, uRegs]
    exact ptrEq count
  have saved : x.mem.readSize .q x.regs.rsp = l.continuation := by
    rw [xMem', xStack]
    exact admitted.continuation
  obtain ⟨t, finished, exit, flen, _, tPc, tLive, tStack, tMem, tStatus, tRegs⟩ :=
    finalize_in_loan os load s x count loans (xMem'.symm ▸ admitted.image) xPc xLive
      admitted.continuationCanonical saved xStack xList xSlot footprint
  have ref := reference_append m s.regs.rdi.toNat s.regs.rsi.toNat supported fits ordered earlier
  refine ⟨t, _, chain_join (chain_join (chain_join (chain_join setup advance) select) append) exit,
    ?_, tPc, ⟨tPc, by rwa [xStack] at tStack, tLive, ?_⟩, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro r keep
    rw [tRegs r keep, xRegs, wRegs, vRegs, uRegs]
    rcases keep with h | h | h | h | h | h <;> subst r <;> rfl
  · exact tStatus.trans (congrArg UInt64.toBitVec (congrArg Prod.fst ref).symm)
  · change memoryBytes t.mem = (reference m s.regs.rdi.toNat s.regs.rsi.toNat).2
    rw [ref, tMem]
    dsimp only
    rw [xList, xMem', xRegs, wRegs, vRegs, uRegs,
      show requestAt m s.regs.rsi.toNat = _ from requestWord]
    let slot := RangesRemove.slotAddress s.regs.rdi.toNat count
    change memoryBytes (((s.mem.writeSize .q (BitVec.ofNat 64 slot)
      (s.mem.readSize .q s.regs.rsi)).writeSize .q (BitVec.ofNat 64 (slot + 8))
      (s.mem.readSize .q (s.regs.rsi + 8))).writeSize .b s.regs.rdi (entryCount s + 1)) = _
    rw [← show BitVec.ofNat 64 s.regs.rdi.toNat = s.regs.rdi by simp,
      writeByte_machine _ _ _ s.regs.rdi.isLt,
      writeWord_machine _ _ _ (by omega : slot + 8 + 8 ≤ 2^64),
      writeWord_machine _ _ _ (by omega : slot + 8 ≤ 2^64)]
    have countByte : UInt8.ofBitVec ((entryCount s + 1).setWidth 8) = UInt8.ofNat (count + 1) := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, BitVec.toNat_add, ← countWord]
    funext a
    simp only [countByte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    let lo := EthLib.Base.ByteOrder.toLE 8 (s.mem.readSize .q s.regs.rsi).toNat
    let hi := EthLib.Base.ByteOrder.toLE 8 (s.mem.readSize .q (s.regs.rsi + 8)).toNat
    change (if a = s.regs.rdi.toNat then UInt8.ofNat (count + 1)
        else if slot + 8 ≤ a ∧ a < slot + 8 + 8 then hi.getD (a - (slot + 8)) 0
        else if slot ≤ a ∧ a < slot + 8 then lo.getD (a - slot) 0 else m a) =
      (if a = s.regs.rdi.toNat then UInt8.ofNat (count + 1)
        else if slot ≤ a ∧ a < slot + 8 then lo.getD (a - slot) 0
        else if slot + 8 ≤ a ∧ a < slot + 16 then hi.getD (a - slot - 8) 0 else m a)
    by_cases header : a = s.regs.rdi.toNat
    · simp only [if_pos header]
    · rw [if_neg header, if_neg header]
      by_cases start : slot ≤ a ∧ a < slot + 8
      · have notStop : ¬ (slot + 8 ≤ a ∧ a < slot + 8 + 8) := by omega
        simp only [if_pos start, if_neg notStop]
      · by_cases stop : slot + 8 ≤ a ∧ a < slot + 16
        · simp only [if_neg start, if_pos stop, Nat.sub_add_eq]
        · simp only [if_neg start, if_neg stop]

end Quic.RangesAdd.X86_64

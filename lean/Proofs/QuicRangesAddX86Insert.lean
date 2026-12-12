import Proofs.QuicRangesAddX86Append

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain Obs)

def shiftBytes (before : ByteMemory) (first past : Nat) : ByteMemory :=
  fun a => if first + 16 ≤ a ∧ a < past + 16 then before (a - 16) else before a

/-- Copying the highest remaining slot composes with the rest of a backward shift. -/
theorem backwards_copy_compose (before copied : ByteMemory) (first edge : Nat)
    (hasSlot : first ≤ edge)
    (one : copied = fun a => if edge + 16 ≤ a ∧ a < edge + 32 then before (edge + (a - (edge + 16)))
      else before a) :
    shiftBytes copied first edge = shiftBytes before first (edge + 16) := by
  subst copied
  funext a
  unfold shiftBytes
  by_cases old : first + 16 ≤ a ∧ a < edge + 16
  · have inside : first + 16 ≤ a ∧ a < edge + 16 + 16 := by omega
    have below : ¬ (edge + 16 ≤ a - 16 ∧ a - 16 < edge + 32) := by omega
    simp [old, inside, below]
  · by_cases high : edge + 16 ≤ a ∧ a < edge + 32
    · have inside : first + 16 ≤ a ∧ a < edge + 16 + 16 := by omega
      simp only [if_neg old, if_pos high, if_pos inside, show edge + (a - (edge + 16)) = a - 16 by omega]
    · have outside : ¬ (first + 16 ≤ a ∧ a < edge + 16 + 16) := by omega
      simp [old, high, outside]

def shiftTrace (base list : Val) (offset : Nat) : Nat → List Obs
  | 0 => []
  | n+1 => insertMoveTrace base (list + BitVec.ofNat 64 (offset + 16 * (n+1))) ++
      shiftTrace base list offset n

def insertFinalTrace (l : Layout) (index count : Nat) : List Obs :=
  ((insertSetupTrace l.code ++ shiftTrace l.code l.list (8+16*index) (count-index)) ++
      insertDoneTrace l.code) ++
    successTrace l.code l.list (BitVec.ofNat 64 (RangesRemove.slotAddress l.list.toNat index)) l.stack

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5000 in
/-- Backward copies reconstruct the entire displaced suffix and preserve linked code. -/
theorem shift_backward_loop (base cont : Val) (rows : Region) (offset n : Nat) (s : Cpu)
    (loaded : HasImage base s.mem) (pc : s.rip = address base 148) (live : s.ms = none)
    (apart : ∀ off ∈ ([148, 151, 153, 157, 161, 164, 168, 172] : List Nat), address base off ≠ cont)
    (canon : canonical (address base 148) = true)
    (valid : rows.Valid) (codeValid : (Region.mk base image.length).Valid)
    (disjoint : rows.Disjoint ⟨base, image.length⟩)
    (room : offset + 16 * n + 16 ≤ rows.size) (first : s.regs.rcx = rows.base + BitVec.ofNat 64 offset)
    (cursor : s.regs.r9 = rows.base + BitVec.ofNat 64 (offset + 16 * n)) :
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 8 * n ∧ trace = shiftTrace base rows.base offset n ∧
      t.rip = address base 148 ∧ t.ms = none ∧ t.regs.r9 = t.regs.rcx ∧
      (∀ r : GPR, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r) ∧
      HasImage base t.mem ∧ memoryBytes t.mem = shiftBytes (memoryBytes s.mem)
        (rows.base.toNat + offset) (rows.base.toNat + offset + 16 * n) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, [], .nil _, rfl, rfl, pc, live, ?_, fun _ _ _ _ => rfl, loaded, ?_⟩
    · exact (by simpa using cursor : s.regs.r9 = rows.base + BitVec.ofNat 64 offset).trans first.symm
    · funext a
      have empty : ¬ (rows.base.toNat + offset + 16 ≤ a ∧ a < rows.base.toNat + offset + 16) := by omega
      simp [shiftBytes, empty]
  | succ n ih =>
    let off := offset + 16 * n
    let edge := rows.base.toNat + off
    have limit : rows.base.toNat + rows.size ≤ 2^64 := valid
    have footprint : off + 32 ≤ rows.size := by dsimp [off]; omega
    have cursorEq : s.regs.r9 = BitVec.ofNat 64 (edge + 16) := by
      rw [cursor]
      have sum : offset + 16 * (n + 1) = off + 16 := by dsimp [off]; omega
      rw [sum, ← show BitVec.ofNat 64 rows.base.toNat = rows.base by simp, ← BitVec.ofNat_add]
      congr 1
    have loAddr : s.regs.r9 + (-16 : Val) = BitVec.ofNat 64 edge := by
      rw [cursorEq, BitVec.ofNat_add, BitVec.add_assoc]
      change BitVec.ofNat 64 edge + (16#64 + -16) = _
      rw [show (16#64 + -16) = 0#64 by decide, BitVec.add_zero]
    have hiAddr : s.regs.r9 + (-8 : Val) = BitVec.ofNat 64 (edge + 8) := by
      rw [cursorEq, BitVec.ofNat_add, BitVec.add_assoc]
      rw [show BitVec.ofNat 64 16 + (-8 : Val) = BitVec.ofNat 64 8 by decide, ← BitVec.ofNat_add]
    have destHi : s.regs.r9 + 8 = BitVec.ofNat 64 (edge + 16 + 8) := by
      rw [cursorEq, show (8 : Val) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    have notFinished : s.regs.r9 ≠ s.regs.rcx := by
      rw [cursor, first]
      intro equal
      have eq : BitVec.ofNat 64 (offset + 16 * (n + 1)) = BitVec.ofNat 64 offset := by bv_omega
      have natEq := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset < 2^64 by omega),
        Nat.mod_eq_of_lt (show offset + 16 * (n + 1) < 2^64 by omega)] at natEq
      omega
    let lo := s.mem.readSize .q (BitVec.ofNat 64 edge)
    let hi := s.mem.readSize .q (BitVec.ofNat 64 (edge + 8))
    have loaded1 : HasImage base (s.mem.writeSize .q s.regs.r9
        (s.mem.readSize .q (s.regs.r9 + (-16 : Val)))) := by
      rw [loAddr, cursorEq]
      exact image_writeWord_of_loans loaded rows codeValid disjoint _ (by dsimp [edge]; omega)
        (by dsimp [edge]; omega) (by dsimp [edge]; omega) lo
    have loaded2 : HasImage base ((s.mem.writeSize .q s.regs.r9
        (s.mem.readSize .q (s.regs.r9 + (-16 : Val)))).writeSize .q (s.regs.r9 + 8)
          (s.mem.readSize .q (s.regs.r9 + (-8 : Val)))) := by
      rw [destHi, hiAddr]
      exact image_writeWord_of_loans loaded1 rows codeValid disjoint _ (by dsimp [edge]; omega)
        (by dsimp [edge]; omega) (by dsimp [edge]; omega) hi
    obtain ⟨u, stepTrace, move, moveLen, moveShape, uPc, uLive, uMem, uRegs⟩ :=
      insert_move base cont s loaded pc live apart canon notFinished loaded1 loaded2
    have uImage : HasImage base u.mem := by rw [uMem]; exact loaded2
    have preserve (r : GPR) (h9 : r ≠ .r9) (h10 : r ≠ .r10) (h11 : r ≠ .r11) :
        u.regs.get r = s.regs.get r := by
      rw [uRegs]
      cases r <;> first | exact (h9 rfl).elim | exact (h10 rfl).elim | exact (h11 rfl).elim | rfl
    have uFirst : u.regs.rcx = rows.base + BitVec.ofNat 64 offset := by
      rw [uRegs]
      exact first
    have uCursor : u.regs.r9 = rows.base + BitVec.ofNat 64 (offset + 16 * n) := by
      rw [uRegs, cursorEq, BitVec.ofNat_add]
      change (BitVec.ofNat 64 edge + 16#64) - 16#64 = _
      rw [BitVec.add_sub_cancel, show edge = rows.base.toNat + off from rfl,
        BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    obtain ⟨t, rest, tail, tailLen, tailShape, atLoop, liveOut, finalCursor, finalRegs, finalImage, bytes⟩ :=
      ih u uImage uPc uLive (by omega) uFirst uCursor
    refine ⟨t, _, chain_join move tail, ?_, ?_, atLoop, liveOut, finalCursor,
      fun r h9 h10 h11 => (finalRegs r h9 h10 h11).trans (preserve r h9 h10 h11), finalImage, ?_⟩
    · rw [List.length_append, moveLen, tailLen]
      omega
    · rw [moveShape, tailShape, shiftTrace, cursor]
    · have copy : memoryBytes u.mem = fun a =>
          if edge + 16 ≤ a ∧ a < edge + 32 then memoryBytes s.mem (edge + (a - (edge + 16)))
          else memoryBytes s.mem a := by
        rw [uMem, hiAddr, loAddr, destHi, cursorEq]
        simpa only [Nat.add_assoc] using copySlot_bytes s.mem edge (edge + 16)
          (by dsimp [edge]; omega) (by dsimp [edge]; omega)
      have composed := backwards_copy_compose (memoryBytes s.mem) (memoryBytes u.mem)
        (rows.base.toNat + offset) edge (by dsimp [edge, off]; omega) copy
      have finish : rows.base.toNat + offset + 16 * (n + 1) = edge + 16 := by
        dsimp [edge, off]; omega
      rw [finish, ← composed]
      simpa only [edge, off, Nat.add_assoc] using bytes

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 5000 in
/-- A selected disjoint insertion with room shifts and writes its precise byte image. -/
theorem insert_from_gap (os : OS) (load : Load os.profile) (entry s : Cpu) (index count : Nat)
    (loans : Loans os.profile image (memoryBytes entry.mem) (layout load entry))
    (loaded : HasImage load.actualEntry s.mem)
    (pc : s.rip = address load.actualEntry 138) (live : s.ms = none)
    (canon : ∀ off ∈ offsets, canonical (address load.actualEntry off) = true)
    (targetCanonical : canonical (layout load entry).continuation = true)
    (saved : s.mem.readSize .q s.regs.rsp = (layout load entry).continuation)
    (stack : s.regs.rsp = entry.regs.rsp) (list : s.regs.rdi = entry.regs.rdi)
    (countReg : s.regs.rax = BitVec.ofNat 64 count) (small : count < 6)
    (room : s.regs.rax ≠ s.regs.r9)
    (first : s.regs.rcx = BitVec.ofNat 64 (RangesRemove.slotAddress entry.regs.rdi.toNat index))
    (past : s.regs.r8 = BitVec.ofNat 64 (RangesRemove.slotAddress entry.regs.rdi.toNat count))
    (indexFits : index ≤ count)
    (slotFits : 8 + 16 * count + 16 ≤ (listLoan (memoryBytes entry.mem) (layout load entry)).size) :
    let start := RangesRemove.slotAddress entry.regs.rdi.toNat index
    let last := RangesRemove.slotAddress entry.regs.rdi.toNat count
    ∃ t trace, Chain (transition load.actualEntry (layout load entry).continuation) s trace t ∧
      trace.length = 11 + 8 * (count - index) ∧
      trace = insertFinalTrace (layout load entry) index count ∧ t.rip = (layout load entry).continuation ∧
      t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0 ∧
      (∀ r, preserved r → t.regs.get r = s.regs.get r) ∧
      memoryBytes t.mem = fun a => if a = entry.regs.rdi.toNat then UInt8.ofNat (count + 1)
        else if start ≤ a ∧ a < start + 8 then
          (EthLib.Base.ByteOrder.toLE 8 s.regs.rsi.toNat).getD (a - start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then
          (EthLib.Base.ByteOrder.toLE 8 s.regs.rdx.toNat).getD (a - start - 8) 0
        else shiftBytes (memoryBytes s.mem) start last a := by
  let l := layout load entry
  let rows := listLoan (memoryBytes entry.mem) l
  let start := RangesRemove.slotAddress entry.regs.rdi.toNat index
  let last := RangesRemove.slotAddress entry.regs.rdi.toNat count
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address load.actualEntry off ≠ l.continuation :=
    fun off member => offset_apart os load entry loans off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have smallRax : s.regs.rax.toNat < 6 := by
    rw [countReg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : count < 2^64)]
    exact small
  obtain ⟨u, setupTrace, setup, setupLen, setupShape, uPc, uLive, uMem, uRegs⟩ :=
    prepare_insert l.code l.continuation s loaded pc live (bound _ (by decide +kernel)) room smallRax
  let offset := 8 + 16 * index
  have startAt : start = rows.base.toNat + offset := by
    change start = entry.regs.rdi.toNat + offset
    simp [start, offset, RangesRemove.slotAddress, Nat.add_assoc]
  have lastAt : last = rows.base.toNat + offset + 16 * (count - index) := by
    change last = entry.regs.rdi.toNat + offset + 16 * (count-index)
    simp only [last, offset, RangesRemove.slotAddress]
    omega
  have lo : u.regs.rcx = rows.base + BitVec.ofNat 64 offset := by
    rw [uRegs, first, show RangesRemove.slotAddress entry.regs.rdi.toNat index = start from rfl,
      startAt, BitVec.ofNat_add]
    simp
  have cursor : u.regs.r9 = rows.base + BitVec.ofNat 64 (offset + 16 * (count-index)) := by
    rw [uRegs, past, show RangesRemove.slotAddress entry.regs.rdi.toNat count = last from rfl,
      lastAt, Nat.add_assoc, BitVec.ofNat_add]
    simp
  have enough : offset + 16 * (count-index) + 16 ≤ rows.size := by
    change 8 + 16 * count + 16 ≤ rows.size at slotFits
    dsimp [offset]
    omega
  obtain ⟨v, moved, moves, moveLen, moveShape, vPc, vLive, reached, vRegs, vImage, vBytes⟩ :=
    shift_backward_loop l.code l.continuation rows offset (count-index) u
      (uMem.symm ▸ loaded) uPc uLive (bound _ (by decide +kernel)) (canon 148 (by decide +kernel))
      loans.list loans.code loans.listCode enough lo cursor
  rw [uMem, ← lastAt, ← startAt] at vBytes
  have vStack : v.regs.rsp = s.regs.rsp := by
    rw [show v.regs.rsp = u.regs.rsp from vRegs .rsp (by decide) (by decide) (by decide), uRegs]
  have haveReturn : v.mem.readSize .q v.regs.rsp = l.continuation := by
    rw [vStack, ← saved]
    apply readSize_of_bytes
    intro i hi
    have stkLen : os.profile.stack = 8 := by cases os <;> rfl
    let a := s.regs.rsp + BitVec.ofNat 64 i
    change memoryBytes v.mem a.toNat = memoryBytes s.mem a.toNat
    rw [vBytes]
    unfold shiftBytes
    rw [if_neg]
    intro copied
    apply loans.listStack a
    · change entry.regs.rdi.toNat ≤ a.toNat ∧ a.toNat < entry.regs.rdi.toNat + rows.size
      change 8 + 16 * count + 16 ≤ rows.size at slotFits
      simp only [start, last, RangesRemove.slotAddress] at copied
      omega
    · have extent : entry.regs.rsp.toNat + os.profile.stack ≤ 2^64 := loans.stack
      have offFits : i < os.profile.stack := by rw [stkLen]; exact hi
      have loc : a.toNat = entry.regs.rsp.toNat + i := by
        dsimp [a]
        rw [stack]
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
          Nat.mod_eq_of_lt (by omega : entry.regs.rsp.toNat + i < 2^64)]
      change entry.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < entry.regs.rsp.toNat + os.profile.stack
      rw [loc]
      omega
  obtain ⟨w, done, finish, doneLen, doneShape, wPc, wLive, wMem, wRegs⟩ :=
    finish_insert l.code l.continuation v vImage vPc vLive (offset_apart os load entry loans 148 (by decide))
      (offset_apart os load entry loans 151 (by decide)) (canon 274 (by decide +kernel)) reached
  have savedW : w.mem.readSize .q w.regs.rsp = l.continuation := by rw [wMem, wRegs, haveReturn]
  have stackW : w.regs.rsp = entry.regs.rsp := by rw [wRegs, vStack, stack]
  have listW : w.regs.rdi = entry.regs.rdi := by
    rw [wRegs, show v.regs.rdi = u.regs.rdi from vRegs .rdi (by decide) (by decide) (by decide),
      uRegs, list]
  have slotW : w.regs.rcx = BitVec.ofNat 64 start := by
    rw [wRegs, show v.regs.rcx = u.regs.rcx from vRegs .rcx (by decide) (by decide) (by decide),
      uRegs, first]
  have fitsW : 8 + 16 * index + 16 ≤ rows.size := by
    change 8 + 16 * count + 16 ≤ rows.size at slotFits
    omega
  obtain ⟨t, finalTrace, final, finalLen, finalShape, tPc, tLive, tStack, tMem, status, tRegs⟩ :=
    finalize_in_loan os load entry w index loans (wMem.symm ▸ vImage) wPc wLive
      targetCanonical savedW stackW listW slotW fitsW
  refine ⟨t, _, chain_join (chain_join (chain_join setup moves) finish) final, ?_, ?_, tPc, tLive,
    by rw [tStack, stackW, stack], status, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [setupShape, moveShape, doneShape, finalShape]
    rfl
  · intro r keep
    rw [tRegs r keep, wRegs,
      vRegs r (by rcases keep with h | h | h | h | h | h <;> subst r <;> decide)
        (by rcases keep with h | h | h | h | h | h <;> subst r <;> decide)
        (by rcases keep with h | h | h | h | h | h <;> subst r <;> decide), uRegs]
    rcases keep with h | h | h | h | h | h <;> subst r <;> rfl
  · have startFits : start + 16 ≤ 2^64 := by
      have limit : entry.regs.rdi.toNat + rows.size ≤ 2 ^ 64 := loans.list
      simp only [start, RangesRemove.slotAddress]
      omega
    have loValue : w.regs.rsi = s.regs.rsi := by
      rw [wRegs, show v.regs.rsi = u.regs.rsi from vRegs .rsi (by decide) (by decide) (by decide), uRegs]
    have hiValue : w.regs.rdx = s.regs.rdx := by
      rw [wRegs, show v.regs.rdx = u.regs.rdx from vRegs .rdx (by decide) (by decide) (by decide), uRegs]
    have countW : w.regs.rax = BitVec.ofNat 64 (count+1) := by
      rw [wRegs, show v.regs.rax = u.regs.rax from vRegs .rax (by decide) (by decide) (by decide),
        uRegs, countReg, BitVec.ofNat_add]
      rfl
    have headerBytes (m : Mem) (a : Val) :
        memoryBytes (m.writeSize .b entry.regs.rdi a) =
          fun q => if q = entry.regs.rdi.toNat then UInt8.ofBitVec (a.setWidth 8) else memoryBytes m q := by
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
        writeByte_machine m entry.regs.rdi.toNat a entry.regs.rdi.isLt
    rw [tMem, loValue, hiValue, countW, listW, headerBytes,
      writeWord_machine _ _ _ (by omega : start + 8 + 8 ≤ 2^64),
      writeWord_machine _ _ _ (by omega : start + 8 ≤ 2^64), wMem, vBytes]
    have countByte : UInt8.ofBitVec ((BitVec.ofNat 64 (count + 1)).setWidth 8) = UInt8.ofNat (count + 1) := by
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
    funext a
    simp only [countByte]
    let lo := EthLib.Base.ByteOrder.toLE 8 s.regs.rsi.toNat
    let hi := EthLib.Base.ByteOrder.toLE 8 s.regs.rdx.toNat
    let after := shiftBytes (memoryBytes s.mem) start last a
    change (if a = entry.regs.rdi.toNat then UInt8.ofNat (count + 1)
        else if start + 8 ≤ a ∧ a < start + 8 + 8 then hi.getD (a - (start + 8)) 0
        else if start ≤ a ∧ a < start + 8 then lo.getD (a - start) 0 else after) =
      (if a = entry.regs.rdi.toNat then UInt8.ofNat (count + 1)
        else if start ≤ a ∧ a < start + 8 then lo.getD (a - start) 0
        else if start + 8 ≤ a ∧ a < start + 16 then hi.getD (a - start - 8) 0 else after)
    by_cases header : a = entry.regs.rdi.toNat
    · simp only [if_pos header]
    · rw [if_neg header, if_neg header]
      by_cases lower : start ≤ a ∧ a < start + 8
      · have notUpper : ¬ (start + 8 ≤ a ∧ a < start + 8 + 8) := by omega
        simp only [if_pos lower, if_neg notUpper]
      · by_cases upper : start + 8 ≤ a ∧ a < start + 16
        · simp only [if_neg lower, if_pos upper, Nat.sub_add_eq]
        · simp only [if_neg lower, if_neg upper]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
/-- Every registered disjoint insertion with room matches the reference and ABI. -/
theorem registered_insert (os : OS) (load : Load os.profile) (s : Cpu) (index : Nat)
    (entered : Entered (registered os) load s)
    (supported : RangesRemove.supportedCapacity (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (fits : RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity)
    (ordered : ¬ (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop <
      (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (indexFits : index ≤ RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat)
    (earlier : ∀ r ∈ (active (memoryBytes s.mem) s.regs.rdi.toNat).take index,
      r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start)
    (gap : ∀ r, ((active (memoryBytes s.mem) s.regs.rdi.toNat).drop index).head? = some r →
      ¬ r.stop < (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.start ∧
        (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).incoming.stop < r.start) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 80 ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 ∧
      trace = scannedTrace (layout load s).code (layout load s).list (layout load s).request
        (BitVec.ofNat 64 (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity) index
        (RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat) ++
          insertFinalTrace (layout load s) index (RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat) := by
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
  have footprint : 8 + 16 * count + 16 ≤ rows.size := by
    rw [listSize, RangesRemove.listSize]
    change count < req.capacity at fits
    omega
  have extent : s.regs.rdi.toNat + rows.size ≤ 2 ^ 64 := loans.list
  have countEnd : RangesRemove.slotAddress s.regs.rdi.toNat count + 16 ≤ 2^64 := by
    unfold RangesRemove.slotAddress
    omega
  let ptr (i : Nat) := s.regs.rdi + 8 + BitVec.ofNat 64 (16 * i)
  have ptrEq (i : Nat) : ptr i = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat i) := by
    simp [ptr, RangesRemove.slotAddress, BitVec.ofNat_add, BitVec.add_assoc]
  have ptrEnd (i : Nat) (hi : i ≤ count) : ptr i = ptr count ↔ i = count := by
    rw [ptrEq, ptrEq]
    constructor
    · intro eq
      have num := congrArg BitVec.toNat eq
      have hiFits : RangesRemove.slotAddress s.regs.rdi.toNat i < 2^64 := by
        simp only [RangesRemove.slotAddress] at countEnd ⊢
        omega
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiFits,
        Nat.mod_eq_of_lt (by omega : RangesRemove.slotAddress s.regs.rdi.toNat count < 2^64)] at num
      simp only [RangesRemove.slotAddress] at num
      omega
    · rintro rfl
      rfl
  let row (i : Nat) := entryAt m (RangesRemove.slotAddress s.regs.rdi.toNat i)
  have rowWord (i : Nat) (hi : i ≤ count) :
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
  have gapWord (hi : index < count) :
      (s.mem.readSize .q s.regs.rsi).toNat ≤ (s.mem.readSize .q (ptr index + 8)).toNat ∧
        (s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q (ptr index)).toNat := by
    have hd : (entries.drop index).head? = some (row index) := by
      rw [List.head?_eq_getElem?, List.getElem?_drop]
      simpa using rowAt index hi
    have h := gap (row index) hd
    change ¬ (row index).stop < req.incoming.start ∧ req.incoming.stop < (row index).start at h
    rw [requestWord, rowWord index (by omega)] at h
    exact ⟨Nat.le_of_not_gt h.1, h.2⟩
  have bound (xs : List Nat) (checked : xs.all (· < 298) = true) :
      ∀ off ∈ xs, address load.actualEntry off ≠ l.continuation :=
    fun off member => offset_apart os load s loans off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  have branches (xs : List Nat) (checked : xs.all (· ∈ offsets) = true) :
      ∀ off ∈ xs, canonical (address load.actualEntry off) = true :=
    fun off member => admitted.codeCanonical off
      (of_decide_eq_true (List.all_eq_true.mp checked off member))
  obtain ⟨u, setupTrace, setup, suLen, setupShape, uPc, uLive, uMem, uRegs⟩ :=
    enter_valid l.code l.continuation s admitted.image admitted.pc admitted.live
      (offset_apart os load s loans) admitted.codeCanonical supportedWord (Nat.le_of_lt room) noReverse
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
    by_cases atEnd : index = count
    · exact Or.inl (vEnd.mpr atEnd)
    · right
      rw [vMem', vRegs, uRegs]
      exact (gapWord (by change index ≤ count at indexFits; omega)).1
  obtain ⟨w, selected, select, selLen, selShape, wPc, wLive, wMem, wRegs⟩ :=
    scan_stop l.code l.continuation v (vMem'.symm ▸ admitted.image) (vPc.trans uPc) vLive
      (bound _ (by decide +kernel)) (branches _ (by decide +kernel)) stops
  have validTrace : setupTrace = validEntryTrace l.code l.list l.request cap := setupShape
  have prefixTrace : scanned = scanPrefixTrace l.code index (l.list+8) := by
    rw [scanShape, uRegs]
    rfl
  have stopShape : selected = scanStopTrace l.code (ptr index) (decide (index = count)) := by
    have cursor : v.regs.rcx = ptr index := by rw [vRegs, uRegs]
    have flag : decide (v.regs.rcx = v.regs.r8) = decide (index = count) := by
      by_cases h : index = count <;> simp [h, vEnd]
    rw [selShape, flag, cursor]
  have capShape : cap = BitVec.ofNat 64 req.capacity := by rw [requestWord]; simp
  have headRun := chain_join (chain_join setup advance) select
  have headLen : (setupTrace ++ scanned ++ selected).length ≤ 20 + 6 * index := by
    simp only [List.length_append]
    omega
  have wMem' := wMem.trans vMem'
  have finish {x : Cpu} {trace : List Obs}
      (head : Chain (transition l.code l.continuation) s trace x) (len : trace.length ≤ 23 + 6 * index)
      (shape : trace = scannedTrace l.code l.list l.request (BitVec.ofNat 64 req.capacity) index count)
      (xPc : x.rip = address l.code 138) (xLive : x.ms = none) (xMem : x.mem = s.mem)
      (regs : ∃ old : Regs, x.regs = {u.regs with
        rcx := ptr index
        r10 := old.r10}) :
      ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 80 ∧
        (registered os).complete load s t ∧ (registered os).abi load s t ∧
        (registered os).status t = (result (registered os) load s).1.toBitVec ∧
        (registered os).after s t = (result (registered os) load s).2 ∧
      trace = scannedTrace (layout load s).code (layout load s).list (layout load s).request
        (BitVec.ofNat 64 (requestAt (memoryBytes s.mem) s.regs.rsi.toNat).capacity) index
        (RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat) ++
          insertFinalTrace (layout load s) index (RangesRemove.count (memoryBytes s.mem) s.regs.rdi.toNat) := by
    obtain ⟨old, xRegs⟩ := regs
    have xStack : x.regs.rsp = s.regs.rsp := by rw [xRegs, uRegs]
    have xList : x.regs.rdi = s.regs.rdi := by rw [xRegs, uRegs]
    have xSaved : x.mem.readSize .q x.regs.rsp = l.continuation := by
      rw [xMem, xStack]
      exact admitted.continuation
    have xCount : x.regs.rax = BitVec.ofNat 64 count := by rw [xRegs, uRegs, countWord]; simp
    have xRoom : x.regs.rax ≠ x.regs.r9 := by
      rw [xRegs, uRegs]
      exact fun equal => Nat.ne_of_lt room (congrArg BitVec.toNat equal)
    have xFirst : x.regs.rcx = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat index) := by
      rw [xRegs]
      exact ptrEq index
    have xPast : x.regs.r8 = BitVec.ofNat 64 (RangesRemove.slotAddress s.regs.rdi.toNat count) := by
      rw [xRegs, uRegs, ← countWord]
      exact ptrEq count
    obtain ⟨t, done, tail, tailLen, tailShape, tPc, tLive, tSp, tStatus, tRegs, tBytes⟩ :=
      insert_from_gap os load s x index count loans (xMem.symm ▸ admitted.image) xPc xLive
        admitted.codeCanonical admitted.continuationCanonical xSaved xStack xList xCount countSmall
        xRoom xFirst xPast indexFits footprint
    have ref := reference_insert m s.regs.rdi.toNat s.regs.rsi.toNat supported fits ordered
      (entries.take index) (entries.drop index) (List.take_append_drop index entries).symm earlier gap
    refine ⟨t, trace ++ done, chain_join head tail, ?_, tPc, ⟨tPc, by rwa [xStack] at tSp, tLive, ?_⟩,
      ?_, ?_, by rw [shape, tailShape]⟩
    · rw [List.length_append, tailLen]
      change index ≤ count at indexFits
      omega
    · intro r hold
      rw [tRegs r hold, xRegs, uRegs]
      rcases hold with h | h | h | h | h | h <;> subst r <;> rfl
    · exact tStatus.trans (congrArg UInt64.toBitVec (congrArg Prod.fst ref).symm)
    · change memoryBytes t.mem = (reference m s.regs.rdi.toNat s.regs.rsi.toNat).2
      rw [tBytes, ref]
      dsimp only
      rw [xRegs, uRegs, xMem, show requestAt m s.regs.rsi.toNat = _ from requestWord]
      have beforeLen : (entries.take index).length = index := by
        rw [List.length_take, active_length, Nat.min_eq_left indexFits]
      have endSlot : RangesRemove.slotAddress s.regs.rdi.toNat (count + 1) =
          RangesRemove.slotAddress s.regs.rdi.toNat count + 16 := by
        simp [RangesRemove.slotAddress]
        omega
      rw [beforeLen, endSlot]
      funext a
      dsimp only [shiftBytes]
  by_cases last : index = count
  · rw [if_pos (vEnd.mpr last)] at wPc
    have shape : setupTrace ++ scanned ++ selected =
        scannedTrace l.code l.list l.request (BitVec.ofNat 64 req.capacity) index count := by
      rw [validTrace, prefixTrace, stopShape, capShape, scannedTrace, if_pos last, List.append_nil]
      rfl
    exact finish headRun (by omega) shape wPc wLive wMem' ⟨w.regs, by rw [wRegs, vRegs, uRegs]⟩
  · rw [if_neg (fun eq => last (vEnd.mp eq))] at wPc
    obtain ⟨x, matched, classify, matLen, matShape, xPc, xLive, xMem, xRegs⟩ :=
      classify_candidate l.code l.continuation w (wMem'.symm ▸ admitted.image) wPc wLive
        (bound _ (by decide +kernel)) (admitted.codeCanonical 138 (by decide +kernel))
    have disjoint : w.regs.rdx.toNat < (w.mem.readSize .q w.regs.rcx).toNat := by
      rw [wMem', wRegs, vRegs, uRegs]
      exact (gapWord (by change index ≤ count at indexFits; omega)).2
    rw [if_pos disjoint] at xPc
    have shape : setupTrace ++ scanned ++ selected ++ matched =
        scannedTrace l.code l.list l.request (BitVec.ofNat 64 req.capacity) index count := by
      rw [validTrace, prefixTrace, stopShape, matShape, capShape, scannedTrace, if_neg last, wRegs, vRegs, uRegs]
      rfl
    refine finish (chain_join headRun classify) ?_ shape xPc xLive (xMem.trans wMem')
      ⟨x.regs, by rw [xRegs, wRegs, vRegs, uRegs]⟩
    rw [List.length_append, matLen]
    omega

end Quic.RangesAdd.X86_64

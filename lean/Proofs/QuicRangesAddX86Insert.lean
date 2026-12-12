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
    ∃ t trace, Chain (transition base cont) s trace t ∧ trace.length = 8 * n ∧
      t.rip = address base 148 ∧ t.ms = none ∧ t.regs.r9 = t.regs.rcx ∧
      (∀ r : GPR, r ≠ .r9 → r ≠ .r10 → r ≠ .r11 → t.regs.get r = s.regs.get r) ∧
      HasImage base t.mem ∧ memoryBytes t.mem = shiftBytes (memoryBytes s.mem)
        (rows.base.toNat + offset) (rows.base.toNat + offset + 16 * n) := by
  induction n generalizing s with
  | zero =>
    refine ⟨s, [], .nil _, rfl, pc, live, ?_, fun _ _ _ _ => rfl, loaded, ?_⟩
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
    obtain ⟨u, stepTrace, move, moveLen, uPc, uLive, uMem, uRegs⟩ :=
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
    obtain ⟨t, rest, tail, tailLen, atLoop, liveOut, finalCursor, finalRegs, finalImage, bytes⟩ :=
      ih u uImage uPc uLive (by omega) uFirst uCursor
    refine ⟨t, _, chain_join move tail, ?_, atLoop, liveOut, finalCursor,
      fun r h9 h10 h11 => (finalRegs r h9 h10 h11).trans (preserve r h9 h10 h11), finalImage, ?_⟩
    · rw [List.length_append, moveLen, tailLen]
      omega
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
      trace.length = 11 + 8 * (count - index) ∧ t.rip = (layout load entry).continuation ∧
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
  obtain ⟨u, setupTrace, setup, setupLen, uPc, uLive, uMem, uRegs⟩ :=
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
  obtain ⟨v, moved, moves, moveLen, vPc, vLive, reached, vRegs, vImage, vBytes⟩ :=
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
  obtain ⟨w, done, finish, doneLen, wPc, wLive, wMem, wRegs⟩ :=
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
  obtain ⟨t, finalTrace, final, finalLen, tPc, tLive, tStack, tMem, status, tRegs⟩ :=
    finalize_in_loan os load entry w index loans (wMem.symm ▸ vImage) wPc wLive
      targetCanonical savedW stackW listW slotW fitsW
  refine ⟨t, _, chain_join (chain_join (chain_join setup moves) finish) final, ?_, tPc, tLive,
    by rw [tStack, stackW, stack], status, ?_, ?_⟩
  · simp only [List.length_append]
    omega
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

end Quic.RangesAdd.X86_64

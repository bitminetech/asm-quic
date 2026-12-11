import Expected.QuicPhaseStartARM64Suffix

namespace Quic.PhaseStart.ARM64

open Arm64
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
open Quic.PTOPeriodUncapped (apart extent connectionSize delayOffset smoothOffset varianceOffset countOffset)
open Quic.PTOPeriodUncapped.ARM64 (ptr addr)

theorem word_roundtrip (m : Memory) (a x : Word) : (m.write64 a x).read64 a = x := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

private theorem write8_perm (m : Memory) (p a : Word) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

private theorem write64_perm (m : Memory) (p a x : Word) :
    (m.write64 p x).perm a = m.perm a := by
  simp only [Memory.write64, write8_perm]

private theorem write64_allPerm (m : Memory) (p a x : Word) (f : Option Perm → Bool) (n : Nat) :
    (m.write64 p x).allPerm f a n = m.allPerm f a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, write64_perm]
    rw [ih]

theorem write64_canWrite (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canWrite a n = m.canWrite a n :=
  write64_allPerm m p a x _ n

private theorem write8_lazy (m : Memory) (p a : Word) (x : BitVec 8) :
    m.isLazyFree a = false → (m.write8 p x).isLazyFree a = false := by
  intro h
  by_cases eq : a = p
  · subst a
    simp only [Memory.isLazyFree, Memory.write8, if_true]
    cases m.rawPerm p <;> rfl
  · simpa only [Memory.isLazyFree, Memory.write8, eq, if_false] using h

private theorem write64_lazy (m : Memory) (p a x : Word) :
    m.isLazyFree a = false → (m.write64 p x).isLazyFree a = false := by
  intro h
  unfold Memory.write64
  repeat' apply write8_lazy
  exact h

private theorem write64_noLazy (m : Memory) (p a x : Word) (n : Nat) :
    m.allNoLazyFree a n = true → (m.write64 p x).allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true]
    exact fun h => ⟨by have lazy := write64_lazy m p a x (by simpa using h.1); simp [lazy], ih _ h.2⟩

theorem write64_canRead (m : Memory) (p a x : Word) (n : Nat) :
    m.canRead a n = true → (m.write64 p x).canRead a n = true := by
  simp only [Memory.canRead, write64_allPerm, Bool.and_eq_true]
  exact fun h => ⟨h.1, write64_noLazy m p a x n h.2⟩

private theorem write64_outside (m : Memory) (p a x : Word)
    (outside : ∀ i < 8, a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p x).cells a = m.cells a := by
  have h0 : a ≠ p := by simpa using outside 0 (by decide)
  have h1 := outside 1 (by decide)
  have h2 := outside 2 (by decide)
  have h3 := outside 3 (by decide)
  have h4 := outside 4 (by decide)
  have h5 := outside 5 (by decide)
  have h6 := outside 6 (by decide)
  have h7 := outside 7 (by decide)
  simp [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7]

theorem write64_readOutside (m : Memory) (p a x : Word) (h : apart a 8 p 8) :
    (m.write64 p x).read64 a = m.read64 a := by
  have cells (i : Nat) (hi : i < 8) :
      (m.write64 p x).cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i) :=
    write64_outside m p _ x (h i hi)
  simp only [Memory.read64, Memory.read8, cells 0 (by decide), cells 1 (by decide),
    cells 2 (by decide), cells 3 (by decide), cells 4 (by decide), cells 5 (by decide),
    cells 6 (by decide), cells 7 (by decide)]

theorem subApart (h : apart a an b bn) (hi : i + m ≤ an) (hj : j + n ≤ bn) :
    apart (a + BitVec.ofNat 64 i) m (b + BitVec.ofNat 64 j) n := by
  intro k hk l hl
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) _ (by omega)

theorem apartSymm (h : apart a an b bn) : apart b bn a an :=
  fun i hi j hj => (h j hj i hi).symm

theorem separateOffset (a : Word) (hi : i + m ≤ j) (hj : j + n ≤ 2^64) :
    apart (a + BitVec.ofNat 64 i) m (a + BitVec.ofNat 64 j) n := by
  intro k hk l hl
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  intro eq
  have eq' : BitVec.ofNat 64 (i + k) = BitVec.ofNat 64 (j + l) := by bv_omega
  have hx := congrArg BitVec.toNat eq'
  simp only [BitVec.toNat_ofNat] at hx
  omega

private theorem read32Stable (m n : Memory) (a : Word)
    (cells : ∀ j < 4, m.cells (a + BitVec.ofNat 64 j) = n.cells (a + BitVec.ofNat 64 j)) :
    m.read32 a = n.read32 a := by
  simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide), cells 2 (by decide), cells 3 (by decide)]

private theorem read32Apart (m : Memory) (p a x : Word) (h : apart a 4 p 8) :
    (m.write64 p x).read32 a = m.read32 a :=
  read32Stable _ _ _ (fun j hj => write64_outside _ _ _ _ (h j hj))

private theorem write64_canExec (m : Memory) (p a x : Word) (n : Nat) :
    (m.write64 p x).canExec a n = m.canExec a n :=
  write64_allPerm m p a x _ n

theorem stableImage {base p x : Word} {m : Memory} {ws : List (BitVec 32)}
    (image : ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      m.canExec a 4 = true ∧ m.read32 a = ws[i.val])
    (h : apart base (4 * ws.length) p 8) :
    ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      (m.write64 p x).canExec a 4 = true ∧ (m.write64 p x).read32 a = ws[i.val] := by
  intro i
  obtain ⟨ha, he, hw⟩ := image i
  refine ⟨ha, (write64_canExec m p _ x 4).trans he, ?_⟩
  rw [read32Apart _ _ _ _ (by
    simpa only [addr, BitVec.add_zero] using
      subApart h (i := 4 * i.val) (j := 0) (m := 4) (n := 8) (by have := i.isLt; omega) (by decide))]
  exact hw


private theorem save48 (base : Word) (s : State) (align : s.spAligned = true)
    (lo : s.mem.canWrite (stackBase s) 8 = true) (hi : s.mem.canWrite (stackBase s + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-48))) s =
      (((s.setMem ((s.mem.write64 (stackBase s) (ptr s 29)).write64 (stackBase s + 8) (ptr s 30))).writeReg64 .sp (stackBase s)).advancePC) := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + (-48#64)) 8 && s.mem.canWrite (s.sp + (-48#64) + 8) 8)
    then _ else _) = _
  change s.mem.canWrite (s.sp - 48#64) 8 = true at lo
  change s.mem.canWrite (s.sp - 48#64 + 8) 8 = true at hi
  rw [← BitVec.sub_eq_add_neg, lo, hi]
  change (((s.setMem ((s.mem.write64 (s.sp + -48#64) (ptr s 29)).write64 (s.sp + -48#64 + 8) (ptr s 30))).writeReg64 .sp (s.sp + -48#64)).advancePC) = _
  rw [← BitVec.sub_eq_add_neg]
  rfl

private theorem saveArgs (base : Word) (s : State) (align : s.spAligned = true)
    (lo : s.mem.canWrite (s.sp + 16) 8 = true) (hi : s.mem.canWrite (s.sp + 24) 8 = true) :
    (program base).evalInst (.stp .W64 .x0 .x1 (.Offset .sp 16)) s =
      (s.setMem ((s.mem.write64 (s.sp + 16) (ptr s 0)).write64 (s.sp + 24) (ptr s 1))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canWrite (s.sp + 16) 8 && s.mem.canWrite (s.sp + 16 + 8) 8) then _ else _) = _
  rw [BitVec.add_assoc s.sp 16 8, show (16 : Word) + 8 = 24 by decide, lo, hi]
  change (s.setMem ((s.mem.write64 (s.sp + 16) (ptr s 0)).write64 (s.sp + 16 + 8) (ptr s 1))).advancePC = _
  rw [BitVec.add_assoc s.sp 16 8]
  rfl

private theorem addClear (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

private theorem setRegAdd (base : Word) (s : State) (dst : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD dst .sp imm false) s =
      (s.writeReg64 dst (s.sp + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1).advancePC = _
  rw [addClear]

private theorem storeSpace (base : Word) (s : State) (align : s.spAligned = true)
    (permit : s.mem.canWrite (s.sp + 32) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr 9) (.Offset .sp 32)) s =
      (s.setMem (s.mem.write64 (s.sp + 32) (ptr s 9))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [align]
  change (if !(s.mem.canWrite (s.sp + 32) 8) then _ else _) = _
  rw [permit]
  rfl

private theorem storeFirst (base : Word) (s : State)
    (permit : s.mem.canWrite (ptr s 0 + phaseFirstOffset) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr 10) (.Offset .x0 0x7e8)) s =
      (s.setMem (s.mem.write64 (ptr s 0 + phaseFirstOffset) (ptr s 10))).advancePC := by
  change (if !(s.mem.canWrite (ptr s 0 + phaseFirstOffset) 8) then _ else _) = _
  rw [permit]
  rfl


private def inst : Nat → Instr
  | 0 => .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-48))
  | 1 => .addSubImm .W64 .ADD (.gpr 29) .sp 0 false
  | 2 => .stp .W64 .x0 .x1 (.Offset .sp 16)
  | 3 => .moveWide .W64 .MOVZ (.gpr 9) 2 0
  | 4 => .str .X64 (.gpr 9) (.Offset .sp 32)
  | 5 => .ldr .W64 .X64 false (.gpr 10) (.Offset .x0 0x540)
  | 6 => .str .X64 (.gpr 10) (.Offset .x0 0x7e8)
  | 7 => .addSubImm .W64 .ADD .x1 .sp 32 false
  | 8 => .addSubImm .W64 .ADD .x2 .sp 40 false
  | _ => .bl (-0x7fd4)

def writes (s : State) (n : Nat) : List (Word × Word) :=
  let f := stackBase s
  let saved := [(f, ptr s 29), (f + 8, ptr s 30)]
  let borrowed := saved ++ [(f + 16, ptr s 0), (f + 24, ptr s 1)]
  let application := borrowed ++ [(f + 32, 2)]
  if n = 0 then [] else if n ≤ 2 then saved else if n ≤ 4 then borrowed
  else if n ≤ 6 then application else application ++ [(ptr s 0 + phaseFirstOffset, nextPN s)]

def frameMemory (s : State) (n : Nat) : Memory :=
  (writes s n).foldl (fun mem (addr, v) => mem.write64 addr v) s.mem

private def stateAt (base : Word) (s : State) (n : Nat) : State :=
  if n = 0 then s else
  let f := stackBase s
  let t := (s.setMem (frameMemory s n)).writeReg64 .sp f
  let t := if n ≥ 2 then t.writeReg64 (.gpr 29) f else t
  let t := if n ≥ 4 then t.writeReg64 (.gpr 9) 2 else t
  let t := if n ≥ 6 then t.writeReg64 (.gpr 10) (nextPN s) else t
  let t := if n ≥ 8 then t.writeReg64 .x1 (f + 32) else t
  let t := if n ≥ 9 then t.writeReg64 .x2 (f + 40) else t
  if n = 10 then (t.writeReg64 .lr (continuation base)).setPC (ptoBase base)
  else t.setPC (addr base n)

theorem statePerm (w : List (Word × Word)) (m : Memory) (a : Word) (n : Nat) :
    (w.foldl (fun mem (addr, v) => mem.write64 addr v) m).canWrite a n = m.canWrite a n := by
  induction w generalizing m with
  | nil => rfl
  | cons head tail ih => rw [List.foldl_cons, ih, write64_canWrite]

theorem stackAligned (s : State) (h : s.sp.toNat % 16 = 0) :
    (stackBase s).toNat % 16 = 0 := by
  unfold stackBase
  rw [BitVec.toNat_sub]
  have bounded := s.sp.isLt
  change (2^64 - 48 + s.sp.toNat) % 2^64 % 16 = 0
  omega

private theorem instrDecode (i : Nat) (h : i < 10) :
    decode words[i]! = some (inst i) := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem savedConnRead (s : State) (offset : Nat) (h : offset + 8 ≤ connectionSize)
    (sep : apart (ptr s 0) connectionSize (stackBase s) 48) :
    (frameMemory s 5).read64 (ptr s 0 + BitVec.ofNat 64 offset) =
      s.mem.read64 (ptr s 0 + BitVec.ofNat 64 offset) := by
  have word (j : Nat) (hj : j ≤ 32) :
      apart (ptr s 0 + BitVec.ofNat 64 offset) 8 (stackBase s + BitVec.ofNat 64 j) 8 :=
    subApart sep h (by omega)
  have w0 : apart (ptr s 0 + BitVec.ofNat 64 offset) 8 (stackBase s) 8 := by
    simpa using word 0 (by decide)
  have stable (n : Nat) (hn : n ≤ 32) (m : Memory) (v : Word) :
    (m.write64 (stackBase s + BitVec.ofNat 64 n) v).read64 (ptr s 0 + BitVec.ofNat 64 offset) =
      m.read64 (ptr s 0 + BitVec.ofNat 64 offset) :=
    write64_readOutside _ _ _ _ (word n hn)
  exact (stable 32 (by decide) (frameMemory s 4) 2).trans
    ((stable 24 (by decide) (((s.mem.write64 (stackBase s) (ptr s 29)).write64
      (stackBase s + 8) (ptr s 30)).write64 (stackBase s + 16) (ptr s 0)) (ptr s 1)).trans
      ((stable 16 (by decide) (frameMemory s 2) (ptr s 0)).trans
        ((stable 8 (by decide) (s.mem.write64 (stackBase s) (ptr s 29)) (ptr s 30)).trans
          (write64_readOutside _ _ _ _ w0))))

private theorem evalPrefix (base : Word) (s : State) (e : Entry base s) (i : Nat) (h : i < 10) :
    (program base).evalInst (inst i) (stateAt base s i) = stateAt base s (i + 1) := by
  have alignedWord (w : Word) (h : w.toNat % 16 = 0) : w &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change w.toNat &&& (2^4-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  have align : s.spAligned = true := by
    simp [State.spAligned, alignedWord _ e.alignedStack]
  have frameAlign : (stackBase s).toNat % 16 = 0 := stackAligned s e.alignedStack
  have stackWrite0 := e.writeStack ⟨0, by decide⟩
  have stackWrite1 := e.writeStack ⟨1, by decide⟩
  have stackWrite2 := e.writeStack ⟨2, by decide⟩
  have stackWrite3 := e.writeStack ⟨3, by decide⟩
  have stackWrite4 := e.writeStack ⟨4, by decide⟩
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (program base).evalInst (inst 0) s = stateAt base s 1
    simp only [inst]
    rw [save48 _ _ align (by simpa using stackWrite0) stackWrite1]
    simp [frameMemory, writes, State.advancePC, State.setPC, State.writeReg64, State.setMem, e.pc, addr]
    rfl
  · simp only [inst]
    rw [setRegAdd]
    simp [stateAt, frameMemory, writes, State.advancePC, State.setPC, State.writeReg64,
      State.readReg64, RegFile.write, addr]
    bv_omega
  · simp only [inst]
    rw [saveArgs]
    · simp [stateAt, frameMemory, writes, State.advancePC, State.setPC, State.writeReg64,
        State.readReg64, State.setMem, RegFile.write, RegFile.read, ptr, addr]
      bv_omega
    · simp [stateAt, State.spAligned, State.writeReg64, State.setPC, alignedWord _ frameAlign]
    · simpa [stateAt, State.writeReg64, State.setPC, State.setMem, frameMemory, statePerm] using stackWrite2
    · simpa [stateAt, State.writeReg64, State.setPC, State.setMem, frameMemory, statePerm] using stackWrite3
  · change ((stateAt base s 3).writeReg64 (.gpr 9) 2).advancePC = _
    simp [stateAt, frameMemory, writes, State.advancePC, State.setPC, State.writeReg64,
      RegFile.write, addr]
    bv_omega
  · simp only [inst]
    rw [storeSpace]
    · simp [stateAt, frameMemory, writes, State.advancePC, State.setPC, State.writeReg64,
        State.readReg64, State.setMem, RegFile.write, RegFile.read, ptr, addr]
      bv_omega
    · simp [stateAt, State.spAligned, State.writeReg64, State.setPC, alignedWord _ frameAlign]
    · simpa [stateAt, State.writeReg64, State.setPC, State.setMem, frameMemory, statePerm] using stackWrite4
  · have permit : (stateAt base s 5).mem.canRead (ptr s 0 + nextOffset) 8 = true := by
      change (frameMemory s 5).canRead (ptr s 0 + nextOffset) 8 = true
      apply write64_canRead
      apply write64_canRead
      apply write64_canRead
      apply write64_canRead
      apply write64_canRead
      exact e.readNext
    have value := savedConnRead s 0x540 (by decide) e.connStack
    simp only [inst]
    change (if !((stateAt base s 5).mem.canRead (ptr s 0 + nextOffset) 8) then _ else _) = _
    rw [permit]
    have memoryValue : (stateAt base s 5).mem.read64 (ptr s 0 + nextOffset) = nextPN s := value
    change ((stateAt base s 5).writeReg64 (.gpr 10) ((stateAt base s 5).mem.read64 (ptr s 0 + nextOffset))).advancePC = _
    rw [memoryValue]
    simp [stateAt, State.advancePC, State.setMem, State.setPC, State.writeReg64, RegFile.write, addr]
    exact ⟨by bv_omega, rfl⟩
  · simp only [inst]
    rw [storeFirst]
    · simp [stateAt, frameMemory, writes, State.advancePC, State.setPC, State.writeReg64,
        State.readReg64, State.setMem, RegFile.write, RegFile.read, ptr, addr]
      bv_omega
    · simpa [stateAt, State.writeReg64, State.setPC, State.readReg64, RegFile.read,
        RegFile.write, State.setMem, ptr, frameMemory, statePerm] using e.writeFirst
  · simp only [inst]
    rw [setRegAdd]
    simp [stateAt, frameMemory, writes, State.advancePC, State.setPC, State.writeReg64,
      State.readReg64, RegFile.write, addr]
    bv_omega
  · simp only [inst]
    rw [setRegAdd]
    simp [stateAt, frameMemory, writes, State.advancePC, State.setPC, State.writeReg64,
      State.readReg64, RegFile.write, addr]
    bv_omega
  · change (((stateAt base s 9).writeReg64 .lr ((stateAt base s 9).pc + 4)).setPC ((stateAt base s 9).pc + (-0x7fd4))) = _
    simp [stateAt, State.writeReg64, State.setPC, RegFile.write, addr, continuation, ptoBase]
    simp only [show frameMemory s 9 = frameMemory s 10 from rfl, BitVec.add_assoc]
    constructor <;> first | rfl | simp <;> bv_omega


theorem frameImage {base : Word} {ws : List (BitVec 32)} (m : Memory)
    (stores : List (Word × Word))
    (original : ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      m.canExec a 4 = true ∧ m.read32 a = ws[i.val])
    (sep : ∀ store ∈ stores, apart base (4 * ws.length) store.1 8) :
    ∀ i : Fin ws.length, let a := addr base i
      let out := stores.foldl (fun mem (addr, value) => mem.write64 addr value) m
      a.toNat % 4 = 0 ∧ out.canExec a 4 = true ∧ out.read32 a = ws[i.val] := by
  induction stores generalizing m with
  | nil => exact original
  | cons head tail ih =>
    apply ih _ (stableImage original (sep head (by simp))) _
    intro w member
    exact sep w (by simp [member])

theorem frameSep {b : Word} {n : Nat} (s : State) (j : Nat)
    (frame : apart b n (stackBase s) 48) (conn : apart b n (ptr s 0) connectionSize) :
    ∀ store ∈ writes s j, apart b n store.1 8 := by
  have stk (i : Nat) (hi : i ≤ 40) :
      apart b n (stackBase s + BitVec.ofNat 64 i) 8 := by
    simpa only [BitVec.add_zero] using subApart frame (i := 0) (j := i) (m := n) (n := 8) (by omega) (by omega)
  have cnt : apart b n (ptr s 0 + phaseFirstOffset) 8 := by
    simpa only [BitVec.add_zero] using subApart conn (i := 0) (j := 0x7e8) (m := n) (n := 8) (by omega) (by decide)
  intro store member
  simp only [writes] at member
  split at member
  · simp at member
  · split at member
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact fun i hi j hj => frame i hi j (by omega)
      · exact stk 8 (by decide)
    · split at member
      · simp at member
        rcases member with rfl | rfl | rfl | rfl
        · exact fun i hi j hj => frame i hi j (by omega)
        · exact stk 8 (by decide)
        · exact stk 16 (by decide)
        · exact stk 24 (by decide)
      · split at member
        · simp at member
          rcases member with rfl | rfl | rfl | rfl | rfl
          · exact fun i hi j hj => frame i hi j (by omega)
          · exact stk 8 (by decide)
          · exact stk 16 (by decide)
          · exact stk 24 (by decide)
          · exact stk 32 (by decide)
        · simp at member
          rcases member with rfl | rfl | rfl | rfl | rfl | rfl
          · exact fun i hi j hj => frame i hi j (by omega)
          · exact stk 8 (by decide)
          · exact stk 16 (by decide)
          · exact stk 24 (by decide)
          · exact stk 32 (by decide)
          · exact cnt

private theorem prefixFetched (base : Word) (s : State) (e : Entry base s) :
    Fetched (program base) s (prefixTrace base s) (stateAt base s 10) := by
  have step (i : Nat) (h : i < 10) {tr : List Event}
      (rest : Fetched (program base) (stateAt base s (i + 1)) tr (stateAt base s 10)) :
      Fetched (program base) (stateAt base s i) (observe (stateAt base s i) (inst i) :: tr) (stateAt base s 10) := by
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    have hmem : (stateAt base s i).mem = frameMemory s i := by
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have pc : (stateAt base s i).pc = addr base i := by
      by_cases z : i = 0
      · subst i; simpa [stateAt, addr] using e.pc
      · simp [stateAt, z, Nat.ne_of_lt h, State.setPC]
    have running : (stateAt base s i).status = .Running := by
      rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact e.running
    have loaded : HasImage base (frameMemory s i) :=
      frameImage s.mem (writes s i) e.image (frameSep s i e.codeStack e.codeConn)
    let k : Fin words.length := ⟨i, by change i < 28; omega⟩
    obtain ⟨aligned, execute, word⟩ := loaded k
    change (addr base i).toNat % 4 = 0 at aligned
    change (frameMemory s i).canExec (addr base i) 4 = true at execute
    change (frameMemory s i).read32 (addr base i) = words[k.val] at word
    have fetch : (program base).fetchMem (stateAt base s i).mem (stateAt base s i).pc = some (inst i) := by
      rw [hmem, pc]
      simp only [program, Program.fetchMem, aligned, execute, word, Bool.not_true, if_false, ne_eq, not_true_eq_false]
      change decode words[k.val] = some (inst i)
      rw [← getElem!_pos words k.val k.isLt]
      exact instrDecode i h
    rw [← evalPrefix base s e i h] at rest
    exact .next running fetch rest
  have final := Fetched.done (p := program base) (stateAt base s 10)
  have trace9 := step 9 (by decide) final
  have trace8 := step 8 (by decide) trace9
  have trace7 := step 7 (by decide) trace8
  have trace6 := step 6 (by decide) trace7
  have trace5 := step 5 (by decide) trace6
  have trace4 := step 4 (by decide) trace5
  have trace3 := step 3 (by decide) trace4
  have trace2 := step 2 (by decide) trace3
  have trace1 := step 1 (by decide) trace2
  have trace0 := step 0 (by decide) trace1
  simpa [prefixTrace, observe, Quic.PTOPeriodUncapped.ARM64.observe, inst, stateAt, addr, e.pc,
    State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.write,
    RegFile.read, stackBase, BitVec.sub_eq_add_neg, ptr, phaseFirstOffset, nextOffset] using trace0


theorem frameRead (m : Memory) (stores : List (Word × Word)) (a : Word) (n : Nat)
    (read : m.canRead a n = true) :
    (stores.foldl (fun mem (addr, value) => mem.write64 addr value) m).canRead a n = true := by
  induction stores generalizing m with
  | nil => exact read
  | cons head tail ih => exact ih _ (write64_canRead m head.1 a head.2 n read)

private theorem connWord (s : State) (offset : Nat) (low : 0x7f0 ≤ offset) (bound : offset + 8 ≤ connectionSize)
    (sep : apart (ptr s 0) connectionSize (stackBase s) 48) :
    (prefixMemory s).read64 (ptr s 0 + BitVec.ofNat 64 offset) =
      s.mem.read64 (ptr s 0 + BitVec.ofNat 64 offset) := by
  have diff : apart (ptr s 0 + BitVec.ofNat 64 offset) 8 (ptr s 0 + phaseFirstOffset) 8 :=
    apartSymm (separateOffset _ (i := 0x7e8) (j := offset) low (by unfold connectionSize at bound; omega))
  change ((frameMemory s 5).write64 (ptr s 0 + phaseFirstOffset) (nextPN s)).read64 _ = _
  rw [write64_readOutside _ _ _ _ diff, savedConnRead _ _ bound sep]

private theorem prefixState (base : Word) (s : State) (e : Entry base s) :
    let t := stateAt base s 10
    Fetched (program base) s (prefixTrace base s) t ∧
      t.mem = prefixMemory s ∧ t.sp = stackBase s ∧
      ptr t 0 = ptr s 0 ∧ ptr t 1 = stackBase s + 32 ∧ ptr t 2 = stackBase s + 40 ∧
      ptr t 29 = stackBase s ∧ ptr t 30 = continuation base ∧
      Quic.PTOPeriodUncapped.ARM64.Entry (ptoBase base) t ∧
      Quic.PTOPeriodUncapped.ARM64.inputs t = ptoInputs s := by
  let t := stateAt base s 10
  have mem : t.mem = prefixMemory s := rfl
  have sp : t.sp = stackBase s := rfl
  have x0 : ptr t 0 = ptr s 0 := rfl
  have x1 : ptr t 1 = stackBase s + 32 := rfl
  have x2 : ptr t 2 = stackBase s + 40 := rfl
  have x29 : ptr t 29 = stackBase s := rfl
  have link : ptr t 30 = continuation base := rfl
  have frameAlign := stackAligned s e.alignedStack
  have frameNat : (stackBase s).toNat + 48 = s.sp.toNat := by
    unfold stackBase
    rw [BitVec.toNat_sub]
    change (2^64 - 48 + s.sp.toNat) % 2^64 + 48 = s.sp.toNat
    have enough := e.stackLarge
    have bounded := s.sp.isLt
    omega
  have stackExtent (n : Nat) (hn : n = 32 ∨ n = 40) :
      extent (stackBase s + BitVec.ofNat 64 n) 8 := by
    have b := s.sp.isLt
    rcases hn with rfl | rfl <;> unfold extent <;> rw [BitVec.toNat_add] <;>
      simp only [BitVec.toNat_ofNat] <;> omega
  have ptoImage : Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) t.mem :=
    frameImage s.mem (writes s 10) e.ptoImage (frameSep s 10 e.ptoStack e.ptoConn)
  have continuationAlign : (continuation base).toNat % 4 = 0 := (e.image ⟨10, by decide⟩).1
  refine ⟨prefixFetched base s e, mem, sp, x0, x1, x2, x29, link, ?_, ?_⟩
  · constructor
    · exact ptoImage
    · rfl
    · exact e.running
    · exact frameAlign
    · exact continuationAlign
    · exact e.connExtent
    · exact stackExtent 32 (Or.inl rfl)
    · exact stackExtent 40 (Or.inr rfl)
    · simpa only [x0, x1, BitVec.add_zero] using subApart e.connStack (i := 0) (j := 32) (m := connectionSize) (n := 8) (by omega) (by decide)
    · simpa only [x0, x2, BitVec.add_zero] using subApart e.connStack (i := 0) (j := 40) (m := connectionSize) (n := 8) (by omega) (by decide)
    · exact separateOffset (stackBase s) (i := 32) (j := 40) (m := 8) (n := 8) (by decide) (by decide)
    · simpa only [x2, BitVec.add_zero] using subApart e.ptoStack (i := 0) (j := 40) (m := 4 * Quic.PTOPeriodUncapped.ARM64.words.length) (n := 8) (by omega) (by decide)
    · exact frameRead s.mem (writes s 10) _ _ (e.readStack ⟨4, by decide⟩)
    · exact frameRead s.mem (writes s 10) _ _ e.readVariance
    · exact frameRead s.mem (writes s 10) _ _ e.readSmooth
    · exact frameRead s.mem (writes s 10) _ _ e.readDelay
    · exact frameRead s.mem (writes s 10) _ _ e.readCount
    · change (frameMemory s 10).canWrite (stackBase s + 40) 8 = true
      rw [frameMemory, statePerm]
      exact e.writeStack ⟨5, by decide⟩
  · have spaceApart : apart (stackBase s + 32) 8 (ptr s 0 + phaseFirstOffset) 8 :=
      subApart (apartSymm e.connStack) (i := 32) (j := 0x7e8) (m := 8) (n := 8) (by decide) (by decide)
    have space : (prefixMemory s).read64 (stackBase s + 32) = 2 := by
      change ((frameMemory s 5).write64 (ptr s 0 + phaseFirstOffset) (nextPN s)).read64 _ = _
      rw [write64_readOutside _ _ _ _ spaceApart]
      change ((frameMemory s 4).write64 (stackBase s + 32) 2).read64 _ = _
      exact word_roundtrip _ _ _
    have count : (prefixMemory s).read64 (ptr s 0 + countOffset) = s.mem.read64 (ptr s 0 + countOffset) :=
      connWord s 0x8f8 (by decide) (by decide) e.connStack
    unfold Quic.PTOPeriodUncapped.ARM64.inputs Quic.PTOPeriodUncapped.ARM64.args Quic.PTOPeriodUncapped.readInputs ptoInputs
    simp only [show (stateAt base s 10).mem = prefixMemory s from mem,
      show ptr (stateAt base s 10) 0 = ptr s 0 from x0,
      show ptr (stateAt base s 10) 1 = stackBase s + 32 from x1, space, count]
    have smooth : (prefixMemory s).read64 (ptr s 0 + smoothOffset) =
        s.mem.read64 (ptr s 0 + smoothOffset) := connWord s 2272 (by decide) (by decide) e.connStack
    have variance : (prefixMemory s).read64 (ptr s 0 + varianceOffset) =
        s.mem.read64 (ptr s 0 + varianceOffset) := connWord s 2280 (by decide) (by decide) e.connStack
    have delay : (prefixMemory s).read64 (ptr s 0 + delayOffset) =
        s.mem.read64 (ptr s 0 + delayOffset) := connWord s 2096 (by decide) (by decide) e.connStack
    rw [smooth, variance, delay]



theorem prefix_equal : PrefixExpected :=
  fun base s e => ⟨stateAt base s 10, prefixState base s e⟩

theorem prepared_ready (base : Word) (s : State) (e : Entry base s) :
    ∃ t, (ptr t 0 = ptr s 0 ∧ ptr t 1 = stackBase s + 32) ∧ PreparedPrefix base s t := by
  obtain ⟨steps, memory, stack, conn, space, output, _, link, call, inputs⟩ := prefixState base s e
  refine ⟨stateAt base s 10, ⟨conn, space⟩, steps, memory, stack, output, link, call, inputs, ?_, rfl⟩
  intro r low high
  have disjoint : r ≠ 1#5 ∧ r ≠ 2#5 ∧ r ≠ 9#5 ∧ r ≠ 29#5 ∧ r ≠ 30#5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro eq; subst r; exact (by decide : ¬19 ≤ _) low
    · intro eq; subst r; exact (by decide : ¬19 ≤ _) low
    · intro eq; subst r; exact (by decide : ¬19 ≤ _) low
    · intro eq; subst r; exact (by decide : ¬_ < 29) high
    · intro eq; subst r; exact (by decide : ¬_ < 29) high
  have temp : r ≠ 10#5 := by intro eq; subst r; exact (by decide : ¬19 ≤ _) low
  simp [temp, stateAt, ptr, State.readReg64, State.setPC, State.setMem, State.writeReg64, RegFile.read,
    RegFile.write, disjoint.1, disjoint.2.1, disjoint.2.2.1, disjoint.2.2.2.1, disjoint.2.2.2.2]

theorem prepared (base : Word) (s : State) (e : Entry base s) :
    ∃ t, PreparedPrefix base s t := by
  obtain ⟨t, _, prep⟩ := prepared_ready base s e
  exact ⟨t, prep⟩

end Quic.PhaseStart.ARM64

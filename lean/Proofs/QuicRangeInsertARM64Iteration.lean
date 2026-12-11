import Expected.QuicRangeInsertARM64Iteration
import Proofs.QuicRangeInsertARM64Decode

namespace Quic.RangeInsert.ARM64
open Arm64

private def compareFlags (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compareCarry (a b : Word) : (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem noCarryAdd (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

theorem subCarry (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)



theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 128 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 32 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have sameExec : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have sameWord : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

/-- An eight-byte store preserves every instruction word when its
destination is separated from all 128 code bytes. -/
theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 128 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (value : BitVec 64) : HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64, BitVec.add_zero]
  refine preserveImage ?_ (by simpa using apart 7 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 6 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 5 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 4 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 3 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 2 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 1 (by decide)) _
  refine preserveImage ?_ (by simpa using apart 0 (by decide)) _
  exact loaded


private theorem zeroFlag (a b : Word) : (compareFlags a b).z = decide (a = b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = _
  rw [subCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have h' : a - b + b = b := by rw [h, BitVec.zero_add]
    rwa [BitVec.sub_add_cancel] at h'
  · intro h
    rw [h, BitVec.sub_self]

private theorem loopContinues (base : Word) (s : State) (cur idx : Word)
    (flags : s.pstate = compareFlags cur idx) (more : idx.toNat < cur.toNat) :
    (program base).evalInst (.bCond .LS 32) s = s.advancePC := by
  have le : idx.toNat ≤ cur.toNat := by omega
  have ne : cur ≠ idx := by intro eq; rw [eq] at more; omega
  simp [Program.evalInst, execInstWithSvc, ConditionHolds, flags, compareCarry, zeroFlag, le, ne]

def regAt (s : State) (r : BitVec 5) (v pc : Word) := (s.writeReg64 (.gpr r) v).setPC pc
def memAt (s : State) (m : Memory) (pc : Word) := (s.setMem m).setPC pc

theorem nextTraceAt {base : Word} {s t u : State} {e : Event} {es : List Event}
    (site : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * site.val)) (seen : observe base s site.val = e)
    (result : (program base).evalInst (instructions[site.val]'(by exact site.isLt)) s = t)
    (rest : Traced base es t u) : Traced base (e :: es) s u :=
  .next pc seen (result ▸ step_instruction loaded running site pc) rest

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

private theorem loadUnscaled (base : Word) (s : State) (dst : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (w s 6 + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.UnscaledOffset (.gpr 6) off)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (w s 6 + off))).advancePC := by
  change s.mem.canRead (s.readReg64 (.gpr 6#5) + off) 8 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg, w]

private theorem storeScaled (base : Word) (s : State) (src : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (w s 6 + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr src) (.Offset (.gpr 6) off)) s =
      (s.setMem (s.mem.write64 (w s 6 + off) (w s src))).advancePC := by
  change s.mem.canWrite (s.readReg64 (.gpr 6#5) + off) 8 = true at allowed
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed, w]

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem iteration : IterationExpected := by
  intro base s image running pc more permits apart
  let dest := destination s
  let lo := s.mem.read64 (dest - 16)
  let hi := s.mem.read64 (dest - 8)
  let m1 := s.mem.write64 dest lo
  let m2 := m1.write64 (dest + 8) hi
  let p1 := (s.setPState (compareFlags (w s 5) (w s 1))).setPC (base + 60)
  let p2 := p1.setPC (base + 64)
  let p3 := regAt p2 6 dest (base + 68)
  let p4 := regAt p3 7 lo (base + 72)
  let p5 := regAt p4 8 hi (base + 76)
  let p6 := memAt p5 m1 (base + 80)
  let p7 := memAt p6 m2 (base + 84)
  let p8 := regAt p7 5 (w s 5 - 1) (base + 88)
  let t := p8.setPC (base + 56)
  obtain ⟨readLo, readHi, writeLo, writeHi⟩ := permits
  have im1 : HasImage base m1 := preserveImage64 image (fun i hi j hj => (apart i j hi hj).1) lo
  have im2 : HasImage base m2 := preserveImage64 im1 (fun i hi j hj => (apart i j hi hj).2) hi
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_, ?_⟩
  · refine nextTraceAt ⟨14, by decide⟩ image running pc (t := p1) rfl ?_ ?_
    · change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 1) .LSL 0) s = _
      simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, compareFlags, p1, w,
        State.readReg, State.writeReg, State.writeReg64, State.advancePC, State.setPState, State.setPC, pc, BitVec.add_assoc]
    refine nextTraceAt ⟨15, by decide⟩ image running rfl (t := p2) rfl ?_ ?_
    · change (program base).evalInst (.bCond .LS 32) p1 = _
      rw [loopContinues base p1 (w s 5) (w s 1) rfl more]
      simp [p1, p2, State.advancePC, State.setPC, BitVec.add_assoc]
    refine nextTraceAt ⟨16, by decide⟩ image running rfl (t := p3) rfl ?_ ?_
    · change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 6) (.gpr 4) (.gpr 5) .LSL 4) p2 = _
      simp [Program.evalInst, execInstWithSvc, evalAddSub, shiftVal, shift64, noCarryAdd, p1, p2, p3,
        dest, destination, regAt, w, State.readReg, State.writeReg, State.advancePC, State.setPC,
        State.setPState, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨17, by decide⟩ image running rfl (t := p4) (by
      simp [observe, dest, p3, regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 7) (.UnscaledOffset (.gpr 6) (-16))) p3 = _
      have ok : p3.mem.canRead (w p3 6 + (-16)) 8 = true := by
        simpa [p3, p2, p1, regAt, w, State.readReg64, State.writeReg64, RegFile.read,
          RegFile.write, State.setPC, State.setPState, BitVec.sub_eq_add_neg, dest] using readLo
      rw [loadUnscaled base p3 7 (-16) ok]
      simp [p3, p4, regAt, lo, w, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    refine nextTraceAt ⟨18, by decide⟩ image running rfl (t := p5) (by
      simp [observe, dest, p3, p4, regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 6) (-8))) p4 = _
      have ok : p4.mem.canRead (w p4 6 + (-8)) 8 = true := by
        simpa [p4, p3, p2, p1, regAt, w, State.readReg64, State.writeReg64, RegFile.read,
          RegFile.write, State.setPC, State.setPState, BitVec.sub_eq_add_neg, dest] using readHi
      rw [loadUnscaled base p4 8 (-8) ok]
      simp [p3, p4, p5, regAt, hi, w, State.advancePC, State.setPC, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    refine nextTraceAt ⟨19, by decide⟩ image running rfl (t := p6) (by
      simp [observe, dest, p3, p4, p5, regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .X64 (.gpr 7) (.Offset (.gpr 6) 0)) p5 = _
      have ok : p5.mem.canWrite (w p5 6 + 0) 8 = true := by
        simpa [p5, p4, p3, p2, p1, regAt, w, State.readReg64, State.writeReg64, RegFile.read,
          RegFile.write, State.setPC, State.setPState, dest] using writeLo
      rw [storeScaled base p5 7 0 ok]
      simp [p3, p4, p5, p6, memAt, regAt, m1, w, State.advancePC, State.setPC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
      simp [State.setMem, p2, p1, State.setPC, State.setPState, BitVec.add_assoc]
    refine nextTraceAt ⟨20, by decide⟩ im1 running rfl (t := p7) (by
      simp [observe, dest, p3, p4, p5, p6, memAt, regAt, w, State.setMem, State.setPC,
        State.readReg64, State.writeReg64, RegFile.read, RegFile.write]) ?_ ?_
    · change (program base).evalInst (.str .X64 (.gpr 8) (.Offset (.gpr 6) 8)) p6 = _
      have ok : p6.mem.canWrite (w p6 6 + 8) 8 = true := by
        simpa [p6, p5, p4, p3, p2, p1, memAt, regAt, w, State.readReg64, State.writeReg64, State.setMem,
          RegFile.read, RegFile.write, State.setPC, State.setPState, dest, m1, write64_canWrite] using writeHi
      rw [storeScaled base p6 8 8 ok]
      simp [p3, p4, p5, p6, p7, memAt, regAt, m2, w, State.setMem, State.advancePC,
        State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    refine nextTraceAt ⟨21, by decide⟩ im2 running rfl (t := p8) rfl ?_ ?_
    · change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 5) (.gpr 5) 1 false) p7 = _
      have subOne (a : Word) : (AddWithCarry64 a 18446744073709551614#64 true).1 = a - 1 :=
        subCarry a 1
      simp [Program.evalInst, execInstWithSvc, evalAddSub, subOne, p1, p2, p3, p4, p5, p6, p7, p8,
        memAt, regAt, w, State.readReg, State.writeReg, State.setMem, State.setPState, State.setPC,
        State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, BitVec.add_assoc]
    exact nextTraceAt ⟨22, by decide⟩ im2 running rfl rfl (by
      change p8.setPC (p8.pc + (-32)) = _
      simp [t, p8, regAt, State.setPC, BitVec.add_assoc]) (.nil _)
  · simp [t, p8, regAt, w, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · intro r r5 r6 r7 r8
    change r ≠ 5#5 at r5
    change r ≠ 6#5 at r6
    change r ≠ 7#5 at r7
    change r ≠ 8#5 at r8
    simp [t, p1, p2, p3, p4, p5, p6, p7, p8, memAt, regAt, State.setMem, State.setPC,
      State.setPState, State.writeReg64, RegFile.read, RegFile.write, r5, r6, r7, r8]

end Quic.RangeInsert.ARM64

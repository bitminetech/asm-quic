import Proofs.QuicDerWrapARM64Prefix

namespace Quic.DerWrap.ARM64

open Arm64 Quic.Baseline

set_option linter.unusedSimpArgs false

local notation "⟦" n "⟧" => instructions[n]

def emitByte (base : Word) (i : Nat) (r : BitVec 5) (s : CPU) : CPU :=
  ((s.setMem (s.mem.write8 (reg s 2) ((reg s r).setWidth 8))).writeReg64 (g 2)
    (reg s 2 + 1)).setPC (site base (i + 1))

private theorem emit (i : Fin words.length) (r : BitVec 5) (different : r ≠ 2#5)
    (opcode : ⟦i.val⟧ = .str .B8 (g r) (.PostIndex (g 2) 1))
    (pc : s.pc = site base i.val) (away : site base i.val ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running)
    (permit : s.mem.canWrite (reg s 2) 1 = true) :
    Segment base resume s [writeEvent base i.val (reg s 2) 1] (emitByte base i.val r s) := by
  have op : (program base).evalInst ⟦i.val⟧ s = emitByte base i.val r s := by
    rw [opcode, storeByte (program base) s r 2 different permit]
    exact nextSite base i.val _ pc
  refine advance i pc away live img op ?_ (.atEnd _)
  simp [opcode, observe, evalAddrMode, pc, writeEvent]

private theorem compare (i j : Nat) (lo : Fin words.length) (hi : Fin words.length)
    (hi' : hi.val = lo.val + 1)
    (cmp : ⟦lo.val⟧ = .addSubImm .W64 .SUBS .xzr (g 4) (BitVec.ofNat 12 i) false)
    (br : ⟦hi.val⟧ = .bCond .CC (BitVec.ofNat 64 (4 * j) - BitVec.ofNat 64 (4 * hi.val)))
    (pc : s.pc = site base lo.val) (away : ∀ k < 30, site base k ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running) :
    Segment base resume s [plain base lo.val, plain base hi.val]
      ((s.setPState (compareFlags (reg s 4) ((BitVec.ofNat 12 i).zeroExtend 64))).setPC
        (site base (if reg s 4 < (BitVec.ofNat 12 i).zeroExtend 64 then j else hi.val + 1))) := by
  let first := (s.setPState (compareFlags (reg s 4) ((BitVec.ofNat 12 i).zeroExtend 64)))
  let mid := first.setPC (site base hi.val)
  have op₁ : (program base).evalInst ⟦lo.val⟧ s = mid := by
    rw [cmp, compareImm]
    change first.advancePC = mid
    rw [nextSite base lo.val first pc, ← hi']
  have jump : BitVec.ofNat 64 (4 * hi.val) +
      (BitVec.ofNat 64 (4 * j) - BitVec.ofNat 64 (4 * hi.val)) = BitVec.ofNat 64 (4 * j) := by
    bv_omega
  have op₂ : (program base).evalInst ⟦hi.val⟧ mid =
      first.setPC (site base (if reg s 4 < (BitVec.ofNat 12 i).zeroExtend 64 then j else hi.val + 1)) := by
    rw [br, condBranch base mid hi.val j _ .CC rfl jump]
    change first.setPC (site base (if ConditionHolds .CC
      (compareFlags (reg s 4) ((BitVec.ofNat 12 i).zeroExtend 64)) then j else hi.val + 1)) = _
    simp [condLT]
  refine advance lo pc (away _ lo.isLt) live img op₁ ?_ <|
    advance hi rfl (away _ hi.isLt) live img op₂ ?_ <| .atEnd _
  · simp [cmp, observe, plain, pc]
  · simp [br, observe, plain, mid, State.setPC]

private theorem setByte (i : Fin words.length) (imm : BitVec 16)
    (op : ⟦i.val⟧ = .moveWide .W32 .MOVZ (g 5) imm 0)
    (pc : s.pc = site base i.val) (away : site base i.val ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running) :
    Segment base resume s [plain base i.val]
      ((s.writeReg64 (g 5) (imm.zeroExtend 64)).setPC (site base (i.val + 1))) := by
  have eq : (program base).evalInst ⟦i.val⟧ s =
      (s.writeReg64 (g 5) (imm.zeroExtend 64)).setPC (site base (i.val + 1)) := by
    rw [op, moveByte]
    exact nextSite base i.val _ pc
  refine advance i pc away live img eq ?_ (.atEnd _)
  simp [op, observe, plain, pc]

private theorem shiftLength (pc : s.pc = site base 14) (away : site base 14 ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running) :
    Segment base resume s [plain base 14]
      ((s.writeReg64 (g 5) (reg s 4 >>> 8)).setPC (site base 15)) := by
  have eq : (program base).evalInst ⟦14⟧ s =
      (s.writeReg64 (g 5) (reg s 4 >>> 8)).setPC (site base 15) := by
    change (program base).evalInst (.bitfield .W64 .UBFM (g 5) (g 4) 8 63) s = _
    rw [shiftWord]
    exact nextSite base 14 _ pc
  refine advance ⟨14, by decide⟩ pc away live img eq ?_ (.atEnd _)
  simp [instructions, observe, plain, pc]

private theorem jumpLast (pc : s.pc = site base 16) (away : site base 16 ≠ resume)
    (img : Image base s.mem) (live : s.status = .Running) :
    Segment base resume s [plain base 16] (s.setPC (site base 19)) := by
  have eq : (program base).evalInst ⟦16⟧ s = s.setPC (site base 19) := by
    change (program base).evalInst (.b 12) s = _
    exact jumpOffset _ _ 16 19 12 pc (by decide)
  refine advance ⟨16, by decide⟩ pc away live img eq ?_ (.atEnd _)
  simp [instructions, observe, plain, pc]

def headerTrace (base dst : Word) (n : Nat) : List Access :=
  [writeEvent base 7 dst 1, plain base 8, plain base 9] ++
  (if n < 128 then []
    else [plain base 10, plain base 11] ++
      if n < 256 then [plain base 17, writeEvent base 18 (dst + 1) 1]
      else [plain base 12, writeEvent base 13 (dst + 1) 1, plain base 14,
        writeEvent base 15 (dst + 2) 1, plain base 16]) ++
  [writeEvent base 19 (atOffset dst (headerSize n - 1)) 1]

def writeSpan (m : Memory) (dst : Word) : List UInt8 → Memory
  | [] => m
  | x :: xs => writeSpan (m.write8 dst x.toBitVec) (dst + 1) xs

theorem spanPerm (m : Memory) (dst : Word) (xs : List UInt8) :
    (writeSpan m dst xs).perm = m.perm := by
  induction xs generalizing m dst with
  | nil => rfl
  | cons x xs ih =>
    rw [writeSpan, ih]
    exact funext (permUnchanged _ _ _)

theorem addrStep (a : Word) (i : Nat) : atOffset (a + 1) i = atOffset a (i + 1) := by
  change atOffset (atOffset a 1) i = atOffset a (i + 1)
  rw [offset_add, Nat.add_comm 1 i]

theorem spanOutside (m : Memory) (dst : Word) (xs : List UInt8) (p : Word)
    (outside : ∀ i < xs.length, p ≠ atOffset dst i) :
    (writeSpan m dst xs).read8 p = m.read8 p := by
  induction xs generalizing m dst with
  | nil => rfl
  | cons x xs ih =>
    rw [writeSpan, ih, readUnchanged]
    · simpa only [atOffset, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using outside 0 (by simp)
    · intro i hi
      rw [addrStep]
      exact outside (i + 1) (by simp; omega)

theorem spanRead (m : Memory) (dst : Word) (xs : List UInt8)
    (unique : ∀ i < xs.length, ∀ j < xs.length, atOffset dst i = atOffset dst j → i = j)
    (i : Nat) (inside : i < xs.length) :
    (writeSpan m dst xs).read8 (atOffset dst i) = xs[i].toBitVec := by
  induction xs generalizing m dst i with
  | nil => simp at inside
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [writeSpan, spanOutside]
      · simp [atOffset, readWritten]
      · intro j hj eq
        have same : atOffset dst 0 = atOffset dst (j + 1) := by
          rw [← addrStep]
          simpa only [atOffset, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using eq
        have := unique 0 (by simp) (j + 1) (by simp; omega) same
        omega
    | succ i =>
      have shifted : atOffset dst (i + 1) = atOffset (dst + 1) i := by
        exact (addrStep dst i).symm
      simp only [writeSpan, List.getElem_cons_succ, shifted]
      apply ih
      · intro j hj k hk e
        have e' : atOffset dst (j + 1) = atOffset dst (k + 1) := by
          rw [← addrStep, ← addrStep]
          exact e
        have h := unique (j + 1) (by simp; omega) (k + 1) (by simp; omega) e'
        omega

structure HeaderResult (base : Word) (s t : CPU) (n : Nat) (tag : UInt8) : Prop where
  finished : t.pc = site base 20
  src : reg t 0 = reg s 0
  dst : reg t 2 = atOffset (reg s 2) (headerSize n)
  bytes : reg t 4 = reg s 4
  initialDst : reg t 6 = reg s 6
  lengthOut : reg t 3 = reg s 3
  memory : t.mem = writeSpan s.mem (reg s 2) (header tag n)
  image : Image base t.mem
  live : t.status = .Running
  frame : CoreFrame s t

private theorem frameEmit (base : Word) (i : Nat) (r : BitVec 5) (s : CPU) :
    CoreFrame s (emitByte base i r s) :=
  (frameMem _ _).trans <| (frameReg _ 2 _ (by decide)).trans <| framePC _ _

private theorem frameCompare (base : Word) (i : Nat) (s : CPU) (count threshold : Word) :
    CoreFrame s ((s.setPState (compareFlags count threshold)).setPC (site base i)) :=
  (framePS _ _).trans (framePC _ _)

private theorem frameSet (base : Word) (i : Nat) (s : CPU) (data : Word) :
    CoreFrame s ((s.writeReg64 (g 5) data).setPC (site base i)) :=
  (frameReg _ 5 _ (by decide)).trans (framePC _ _)

theorem emitHeader (tag : UInt8) (pc : s.pc = site base 7)
    (away : ∀ i < 30, site base i ≠ resume)
    (startImg : Image base s.mem) (live : s.status = .Running)
    (readCount : (reg s 4).toNat = n)
    (readTag : reg s 5 = tag.toBitVec.zeroExtend 64)
    (writable : ∀ i < headerSize n, s.mem.canWrite (atOffset (reg s 2) i) 1 = true)
    (separate : ∀ i < headerSize n, ∀ j < 120, atOffset (reg s 2) i ≠ atOffset base j) :
    ∃ t, Segment base resume s (headerTrace base (reg s 2) n) t ∧
      HeaderResult base s t n tag := by
  change (reg s 4#5).toNat = n at readCount
  let first := emitByte base 7 5 s
  have headerPos := headerSize_pos n
  have w0 : s.mem.canWrite (reg s 2) 1 = true := by simpa [atOffset] using writable 0 headerPos
  have d0 : ∀ j < 120, reg s 2 ≠ atOffset base j := by
    simpa [atOffset] using separate 0 headerPos
  have step₀ : Segment base resume s _ first :=
    emit ⟨7, by decide⟩ 5 (by decide) rfl pc (away 7 (by decide)) startImg live w0
  have img₁ : Image base first.mem := preserveImage startImg d0 _
  have lt128 : reg first 4 < 128#64 ↔ n < 128 := by
    change reg s 4 < 128#64 ↔ n < 128
    simp [BitVec.lt_def, readCount]
  have test₁ := compare (base := base) (resume := resume) (s := first)
    128 19 ⟨8, by decide⟩ ⟨9, by decide⟩ rfl rfl (by decide) rfl away img₁ live
  simp only [show (BitVec.ofNat 12 128).zeroExtend 64 = 128#64 from rfl, lt128] at test₁
  have tagMem : first.mem = s.mem.write8 (reg s 2) tag.toBitVec := by
    change s.mem.write8 (reg s 2) ((reg s 5).setWidth 8) = _
    rw [readTag]
    simp
  have byteLow : (reg s 4).setWidth 8 = (UInt8.ofNat n).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [readCount, UInt8.toBitVec, UInt8.ofNat]
  have byteHigh : ((reg s 4 >>> 8).setWidth 8) = (UInt8.ofNat (n / 256)).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, readCount, UInt8.toBitVec, UInt8.ofNat]
  let lo := fun j => (first.setPState (compareFlags (reg s 4) 128)).setPC (site base j)
  have step₁ : Segment base resume first [plain base 8, plain base 9]
      (lo (if n < 128 then 19 else 10)) := test₁
  have h1perm : first.mem.perm = s.mem.perm := funext (permUnchanged _ _ _)
  have ptr₂ : atOffset (reg s 2) 2 = reg s 2 + 1 + 1 := by
    simp [atOffset, BitVec.add_assoc]
  have ptr₃ : atOffset (reg s 2) 3 = reg s 2 + 1 + 1 + 1 := by
    simp [atOffset, BitVec.add_assoc]
  have ptr₄ : atOffset (reg s 2) 4 = reg s 2 + 1 + 1 + 1 + 1 := by
    simp [atOffset, BitVec.add_assoc]
  by_cases short : n < 128
  · rw [if_pos short] at step₁
    let t := emitByte base 19 4 (lo 19)
    have len : headerSize n = 2 := by simp [headerSize, short]
    have can : (lo 19).mem.canWrite (reg (lo 19) 2) 1 = true := by
      change first.mem.canWrite _ _ = true
      rw [writePermUnchanged h1perm]
      exact writable 1 (by rw [len]; decide)
    have apart : ∀ j < 120, reg (lo 19) 2 ≠ atOffset base j :=
      separate 1 (by rw [len]; decide)
    have lastStep := emit (s := lo 19) ⟨19, by decide⟩ 4 (by decide) rfl rfl
      (away 19 (by decide)) img₁ live can
    have joined := (step₀.join step₁).join lastStep
    refine ⟨t, ?_, ?_⟩
    · simpa [headerTrace, short, len, atOffset] using joined
    · refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, preserveImage img₁ apart _, live, ?_⟩
      · rw [len, ptr₂]; rfl
      · change first.mem.write8 (reg s 2 + 1) ((reg s 4).setWidth 8) = _
        rw [tagMem, byteLow]
        simp [writeSpan, header, lengthOctets, short]
      · exact (frameEmit _ _ _ _).trans <|
          (frameCompare _ _ _ _ _).trans (frameEmit _ _ _ _)
  · rw [if_neg short] at step₁
    have lt256 : reg (lo 10) 4 < 256#64 ↔ n < 256 := by
      change reg s 4 < 256#64 ↔ n < 256
      simp [BitVec.lt_def, readCount]
    have test₂ := compare (base := base) (resume := resume) (s := lo 10)
      256 17 ⟨10, by decide⟩ ⟨11, by decide⟩ rfl rfl (by decide) rfl away img₁ live
    simp only [show (BitVec.ofNat 12 256).zeroExtend 64 = 256#64 from rfl, lt256] at test₂
    let hi := fun j => ((lo 10).setPState (compareFlags (reg s 4) 256)).setPC (site base j)
    have step₂ : Segment base resume (lo 10) [plain base 10, plain base 11]
        (hi (if n < 256 then 17 else 12)) := test₂
    by_cases single : n < 256
    · rw [if_pos single] at step₂
      let a := ((hi 17).writeReg64 (g 5) 129).setPC (site base 18)
      let b := emitByte base 18 5 a
      let t := emitByte base 19 4 b
      have len : headerSize n = 3 := by simp [headerSize, short, single]
      have can₁ : a.mem.canWrite (reg a 2) 1 = true := by
        change first.mem.canWrite _ _ = true
        rw [writePermUnchanged h1perm]
        exact writable 1 (by rw [len]; decide)
      have apart₁ : ∀ j < 120, reg a 2 ≠ atOffset base j := separate 1 (by rw [len]; decide)
      have img₂ : Image base b.mem := preserveImage img₁ apart₁ _
      have perm₂ : b.mem.perm = s.mem.perm := (funext (permUnchanged a.mem (reg a 2) _)).trans h1perm
      have can₂ : b.mem.canWrite (reg b 2) 1 = true := by
        rw [writePermUnchanged perm₂]
        simpa only [ptr₂] using writable 2 (by rw [len]; decide)
      have apart₂ : ∀ j < 120, reg b 2 ≠ atOffset base j := by
        simpa only [ptr₂] using separate 2 (by rw [len]; decide)
      have set₁ : Segment base resume (hi 17) [plain base 17] a :=
        setByte ⟨17, by decide⟩ 129 rfl rfl (away 17 (by decide)) img₁ live
      have store₁ : Segment base resume a [writeEvent base 18 (reg a 2) 1] b :=
        emit ⟨18, by decide⟩ 5 (by decide) rfl rfl (away 18 (by decide)) img₁ live can₁
      have lastStep : Segment base resume b [writeEvent base 19 (reg b 2) 1] t :=
        emit ⟨19, by decide⟩ 4 (by decide) rfl rfl (away 19 (by decide)) img₂ live can₂
      have joined := ((((step₀.join step₁).join step₂).join set₁).join store₁).join lastStep
      refine ⟨t, ?_, ?_⟩
      · have ra : reg a 2#5 = reg s 2 + 1 := rfl
        have rb : reg b 2#5 = reg s 2 + 1 + 1 := rfl
        simpa [headerTrace, short, single, len, ra, rb, atOffset, BitVec.add_assoc] using joined
      · refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, preserveImage img₂ apart₂ _, live, ?_⟩
        · rw [len, ptr₃]; rfl
        · change (first.mem.write8 (reg s 2 + 1) 129).write8
            (reg s 2 + 1 + 1) ((reg s 4).setWidth 8) = _
          rw [tagMem, byteLow]
          simp [writeSpan, header, lengthOctets, short, single]
        · exact (frameEmit _ _ _ _).trans <|
            (frameCompare _ _ _ _ _).trans <| (frameCompare _ _ _ _ _).trans <|
            (frameSet _ _ _ _).trans <| (frameEmit _ _ _ _).trans (frameEmit _ _ _ _)
    · rw [if_neg single] at step₂
      let a := ((hi 12).writeReg64 (g 5) 130).setPC (site base 13)
      let b := emitByte base 13 5 a
      let c := (b.writeReg64 (g 5) (reg s 4 >>> 8)).setPC (site base 15)
      let d := emitByte base 15 5 c
      let e := d.setPC (site base 19)
      let t := emitByte base 19 4 e
      have len : headerSize n = 4 := by simp [headerSize, short, single]
      have can₁ : a.mem.canWrite (reg a 2) 1 = true := by
        change first.mem.canWrite _ _ = true
        rw [writePermUnchanged h1perm]
        exact writable 1 (by rw [len]; decide)
      have apart₁ : ∀ j < 120, reg a 2 ≠ atOffset base j := separate 1 (by rw [len]; decide)
      have img₂ : Image base b.mem := preserveImage img₁ apart₁ _
      have perm₂ : b.mem.perm = s.mem.perm := (funext (permUnchanged a.mem (reg a 2) _)).trans h1perm
      have can₂ : c.mem.canWrite (reg c 2) 1 = true := by
        change b.mem.canWrite _ _ = true
        rw [writePermUnchanged perm₂]
        simpa only [ptr₂] using writable 2 (by rw [len]; decide)
      have apart₂ : ∀ j < 120, reg c 2 ≠ atOffset base j := by
        simpa only [ptr₂] using separate 2 (by rw [len]; decide)
      have img₃ : Image base d.mem := preserveImage img₂ apart₂ _
      have perm₃ : d.mem.perm = s.mem.perm := (funext (permUnchanged c.mem (reg c 2) _)).trans perm₂
      have can₃ : e.mem.canWrite (reg e 2) 1 = true := by
        change d.mem.canWrite _ _ = true
        rw [writePermUnchanged perm₃]
        simpa only [ptr₃] using writable 3 (by rw [len]; decide)
      have apart₃ : ∀ j < 120, reg e 2 ≠ atOffset base j := by
        simpa only [ptr₃] using separate 3 (by rw [len]; decide)
      have set₁ : Segment base resume (hi 12) [plain base 12] a :=
        setByte ⟨12, by decide⟩ 130 rfl rfl (away 12 (by decide)) img₁ live
      have store₁ : Segment base resume a [writeEvent base 13 (reg a 2) 1] b :=
        emit ⟨13, by decide⟩ 5 (by decide) rfl rfl (away 13 (by decide)) img₁ live can₁
      have shift : Segment base resume b [plain base 14] c :=
        shiftLength rfl (away 14 (by decide)) img₂ live
      have store₂ : Segment base resume c [writeEvent base 15 (reg c 2) 1] d :=
        emit ⟨15, by decide⟩ 5 (by decide) rfl rfl (away 15 (by decide)) img₂ live can₂
      have jump : Segment base resume d [plain base 16] e :=
        jumpLast rfl (away 16 (by decide)) img₃ live
      have lastStep : Segment base resume e [writeEvent base 19 (reg e 2) 1] t :=
        emit ⟨19, by decide⟩ 4 (by decide) rfl rfl (away 19 (by decide)) img₃ live can₃
      have joined := (((((((step₀.join step₁).join step₂).join set₁).join store₁).join shift).join store₂).join jump).join lastStep
      refine ⟨t, ?_, ?_⟩
      · have ra : reg a 2#5 = reg s 2 + 1 := rfl
        have rc : reg c 2#5 = reg s 2 + 2 := by
          change reg s 2 + 1 + 1 = _
          simp [BitVec.add_assoc]
        have re : reg e 2#5 = reg s 2 + 1 + 1 + 1 := rfl
        simpa [headerTrace, short, single, len, ra, rc, re, atOffset, BitVec.add_assoc] using joined
      · refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, preserveImage img₃ apart₃ _, live, ?_⟩
        · rw [len, ptr₄]; rfl
        · change ((first.mem.write8 (reg s 2 + 1) 130).write8 (reg s 2 + 1 + 1)
              ((reg s 4 >>> 8).setWidth 8)).write8
              (reg s 2 + 1 + 1 + 1) ((reg s 4).setWidth 8) = _
          rw [tagMem, byteLow, byteHigh]
          simp [writeSpan, header, lengthOctets, short, single]
        · exact (frameEmit _ _ _ _).trans <|
            (frameCompare _ _ _ _ _).trans <| (frameCompare _ _ _ _ _).trans <|
            (frameSet _ _ _ _).trans <| (frameEmit _ _ _ _).trans <|
            (frameSet _ _ _ _).trans <| (frameEmit _ _ _ _).trans <|
            (framePC _ _).trans (frameEmit _ _ _ _)

end Quic.DerWrap.ARM64

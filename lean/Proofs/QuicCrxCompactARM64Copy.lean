import Proofs.QuicCrxCompactARM64Count

namespace Quic.CrxCompact.ARM64

open Arm64 Quic.Baseline

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def cmp (a b : Word) : PState := (AddWithCarry64 a (~~~b) true).2

private theorem cmpCarry (a b : Word) : (cmp a b).c = decide (b.toNat ≤ a.toNat) := by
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

theorem addNoCarry (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

def copyIteration (base src dst : Word) : List Observation :=
  [plain base 38, plain base 39,
   ⟨⟨.fetch, site base 40, 4⟩, [⟨.read, src, 1⟩], []⟩,
   ⟨⟨.fetch, site base 41, 4⟩, [⟨.write, dst, 1⟩], []⟩,
   plain base 42, plain base 43]

def copiedOne (base : Word) (s : State) : State :=
  let i := reg s.cpu 8
  let byte := s.cpu.mem.read8 (reg s.cpu 6 + i)
  let flags := s.cpu.setPState (cmp i (reg s.cpu 5))
  let loaded := flags.writeReg64 (g 7) (byte.zeroExtend 64)
  let stored := loaded.setMem (s.cpu.mem.write8 (reg s.cpu 1 + i) byte)
  {s with cpu := (stored.writeReg64 (g 8) (i + 1)).setPC (site base 38)}

theorem copyOne {base stop : Word} {s : State}
    (pc : s.cpu.pc = site base 38) (live : s.cpu.status = .Running)
    (img : Image base s.cpu.mem) (away : ∀ i : Fin words.length, site base i.val ≠ stop)
    (iter : (reg s.cpu 8).toNat < (reg s.cpu 5).toNat)
    (read : s.cpu.mem.canRead (reg s.cpu 6 + reg s.cpu 8) 1 = true)
    (write : s.cpu.mem.canWrite (reg s.cpu 1 + reg s.cpu 8) 1 = true)
    (apart : ∀ j < 288, reg s.cpu 1 + reg s.cpu 8 ≠ offset base j) :
    Chain (step base stop) s
      (copyIteration base (reg s.cpu 6 + reg s.cpu 8) (reg s.cpu 1 + reg s.cpu 8))
      (copiedOne base s) := by
  let flags := cmp (reg s.cpu 8) (reg s.cpu 5)
  let byte := s.cpu.mem.read8 (reg s.cpu 6 + reg s.cpu 8)
  let a := (s.cpu.setPState flags).setPC (site base 39)
  let b := a.setPC (site base 40)
  let c := (b.writeReg64 (g 7) (byte.zeroExtend 64)).setPC (site base 41)
  let mem := s.cpu.mem.write8 (reg s.cpu 1 + reg s.cpu 8) byte
  let d := (c.setMem mem).setPC (site base 42)
  let e := (d.writeReg64 (g 8) (reg s.cpu 8 + 1)).setPC (site base 43)
  have comparison : (program base).evalInst instructions[38] s.cpu = a := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 8) (g 5) .LSL 0) s.cpu = a
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, State.writeReg64, State.readReg64, State.advancePC, State.setPC, State.setPState,
      pc, site, offset, BitVec.add_assoc, a, flags, cmp]
  have branch : (program base).evalInst instructions[39] a = b := by
    change (program base).evalInst (.bCond .CS 20) a = b
    have notCarry : ConditionHolds .CS flags = false := by
      change flags.c = false
      rw [cmpCarry]
      exact decide_eq_false (by omega)
    simp [Program.evalInst, execInstWithSvc, notCarry, b, a, State.advancePC, State.setPC, State.setPState,
      site, offset, BitVec.add_assoc]
  have load : (program base).evalInst instructions[40] b = c := by
    change (program base).evalInst
      (.ldr .W32 .B8 false (g 7) (.RegOffset (g 6) (g 8) .UXTX 0)) b = c
    have rd : s.cpu.mem.canRead (s.cpu.regs.read 6#5 + s.cpu.regs.read 8#5) 1 = true := read
    simp [Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.readSized, rd, byte, a, b, c,
      State.readReg64, State.writeReg64, State.writeReg, State.advancePC,
      State.setPC, State.setPState, site, offset, BitVec.add_assoc, extendVal]
  have store : (program base).evalInst instructions[41] c = d := by
    change (program base).evalInst (.str .B8 (g 7) (.RegOffset (g 1) (g 8) .UXTX 0)) c = d
    have wr : s.cpu.mem.canWrite (s.cpu.regs.regs 1#5 + s.cpu.regs.regs 8#5) 1 = true := write
    simp [Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, Memory.writeSized, wr, byte, a, b, c, d, mem,
      State.readReg64, State.writeReg64, State.advancePC,
      State.setPC, State.setPState, State.setMem, RegFile.read, RegFile.write, site, offset,
      BitVec.add_assoc, extendVal]
  have inc : (program base).evalInst instructions[42] d = e := by
    change (program base).evalInst (.addSubImm .W64 .ADD (g 8) (g 8) 1 false) d = e
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, addNoCarry,
      a, b, c, d, e, State.setPState, State.advancePC, State.setPC, State.setMem,
      State.readReg64, State.readReg, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      site, offset, BitVec.add_assoc]
  have back : (program base).evalInst instructions[43] e = (copiedOne base s).cpu := by
    change (program base).evalInst (.b (-20)) e = _
    simp [Program.evalInst, execInstWithSvc, copiedOne, a, b, c, d, e,
      State.setPC, State.setPState, State.writeReg64, State.setMem, mem, byte, flags,
      site, offset, BitVec.add_assoc]
  have imgAfter : Image base mem := preserveImage img apart byte
  have w₀ := atStep (s := s) (t := {s with cpu := a}) (i := ⟨38, by decide⟩)
    img live pc (away _) comparison rfl (o := plain base 38) (by simp [plain, observe, instructions, pc])
  have w₁ := atStep (s := {s with cpu := a}) (t := {s with cpu := b}) (i := ⟨39, by decide⟩)
    img live rfl (away _) branch rfl (o := plain base 39) rfl
  have w₂ := atStep (s := {s with cpu := b}) (t := {s with cpu := c}) (i := ⟨40, by decide⟩)
    img live rfl (away _) load rfl
    (o := ⟨⟨.fetch, site base 40, 4⟩, [⟨.read, reg s.cpu 6 + reg s.cpu 8, 1⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, extendVal, b, a, State.setPC, State.setPState, State.readReg64])
  have w₃ := atStep (s := {s with cpu := c}) (t := {s with cpu := d}) (i := ⟨41, by decide⟩)
    img live rfl (away _) store rfl
    (o := ⟨⟨.fetch, site base 41, 4⟩, [⟨.write, reg s.cpu 1 + reg s.cpu 8, 1⟩], []⟩)
    (by simp [observe, instructions, evalAddrMode, extendVal, b, a, c, State.setPC,
      State.setPState, State.writeReg64, State.readReg64, RegFile.read, RegFile.write])
  have w₄ := atStep (s := {s with cpu := d}) (t := {s with cpu := e}) (i := ⟨42, by decide⟩)
    imgAfter live rfl (away _) inc rfl (o := plain base 42) rfl
  have w₅ := atStep (s := {s with cpu := e}) (t := copiedOne base s) (i := ⟨43, by decide⟩)
    imgAfter live rfl (away _) back rfl (o := plain base 43) rfl
  exact chainAppend w₀ (chainAppend w₁ (chainAppend w₂ (chainAppend w₃ (chainAppend w₄ w₅))))

def copyTrace (base source target : Word) (i : Nat) : Nat → List Observation
  | 0 => [plain base 38, plain base 39]
  | n+1 => copyIteration base (offset source i) (offset target i) ++
      copyTrace base source target (i+1) n

theorem copyTraceLength (base source target : Word) (i n : Nat) :
    (copyTrace base source target i n).length = 6 * n + 2 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [copyTrace, copyIteration, ih]; omega

structure CopyLoan (base : Word) (i n : Nat) (s : State) : Prop where
  index : (reg s.cpu 8).toNat = i
  length : (reg s.cpu 5).toNat = i + n
  pc : s.cpu.pc = site base 38
  live : s.cpu.status = .Running
  image : Image base s.cpu.mem
  readable : ∀ j, i ≤ j → j < i+n → s.cpu.mem.canRead (offset (reg s.cpu 6) j) 1 = true
  writable : ∀ j, i ≤ j → j < i+n → s.cpu.mem.canWrite (offset (reg s.cpu 1) j) 1 = true
  sourceAhead : ∀ j k, i ≤ k → k ≤ j → j < i+n →
    offset (reg s.cpu 6) j ≠ offset (reg s.cpu 1) k
  codeApart : ∀ j, i ≤ j → j < i+n → ∀ k < 288, offset (reg s.cpu 1) j ≠ offset base k
  targetDistinct : ∀ j k, i ≤ j → j < i+n → i ≤ k → k < i+n →
    offset (reg s.cpu 1) j = offset (reg s.cpu 1) k → j = k

structure CopyResult (base : Word) (i n : Nat) (s t : State) : Prop where
  pc : t.cpu.pc = site base 44
  live : t.cpu.status = .Running
  image : Image base t.cpu.mem
  index : (reg t.cpu 8).toNat = i+n
  preservedRegs : ∀ r : BitVec 5, r ≠ 7 → r ≠ 8 → reg t.cpu r = reg s.cpu r
  core : {t.cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem} = s.cpu
  outside : t.outside = s.outside
  permissions : t.cpu.mem.perm = s.cpu.mem.perm
  saved : ∀ r : BitVec 5, 9 < r.toNat → t.cpu.regs.read r = s.cpu.regs.read r
  readGrants : ∀ q n, s.cpu.mem.canRead q n = true → t.cpu.mem.canRead q n = true
  copied : ∀ j, i ≤ j → j < i+n →
    t.cpu.mem.read8 (offset (reg s.cpu 1) j) = s.cpu.mem.read8 (offset (reg s.cpu 6) j)
  unchanged : ∀ a, (∀ j, i ≤ j → j < i+n → a ≠ offset (reg s.cpu 1) j) →
    t.cpu.mem.read8 a = s.cpu.mem.read8 a

private theorem copyExit {base stop : Word} {i : Nat} {s : State}
    (loan : CopyLoan base i 0 s) (away : ∀ n : Fin words.length, site base n.val ≠ stop) :
    ∃ t, Chain (step base stop) s (copyTrace base (reg s.cpu 6) (reg s.cpu 1) i 0) t ∧
      CopyResult base i 0 s t := by
  let flags := cmp (reg s.cpu 8) (reg s.cpu 5)
  let a := (s.cpu.setPState flags).setPC (site base 39)
  let t := {s with cpu := a.setPC (site base 44)}
  have cmpEffect : (program base).evalInst instructions[38] s.cpu = a := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (g 8) (g 5) .LSL 0) s.cpu = a
    simp [Program.evalInst, execInstWithSvc, execAddSubShift, evalAddSub, shiftVal, shift64,
      State.readReg, State.writeReg, State.writeReg64, State.readReg64, State.advancePC,
      State.setPC, State.setPState, loan.pc, site, offset, BitVec.add_assoc, a, flags, cmp]
  have jump : (program base).evalInst instructions[39] a = t.cpu := by
    change (program base).evalInst (.bCond .CS 20) a = t.cpu
    have carry : ConditionHolds .CS flags = true := by
      change flags.c = true
      rw [cmpCarry]
      exact decide_eq_true (by rw [loan.index, loan.length]; omega)
    simp [Program.evalInst, execInstWithSvc, a, t, carry, State.setPC,
      State.setPState, site, offset, BitVec.add_assoc]
  have first := atStep (s := s) (t := {s with cpu := a}) (i := ⟨38, by decide⟩)
    loan.image loan.live loan.pc (away _) cmpEffect rfl (o := plain base 38)
    (by simp [observe, instructions, plain, loan.pc])
  have next := atStep (s := {s with cpu := a}) (t := t) (i := ⟨39, by decide⟩)
    loan.image loan.live rfl (away _) jump rfl (o := plain base 39) rfl
  refine ⟨t, chainAppend first next, rfl, loan.live, loan.image, ?_, ?_, ?_, rfl, rfl, (fun _ _ => rfl), (fun _ _ h => h), ?_, ?_⟩
  · simpa using loan.index
  · intro _ _ _
    rfl
  · cases s
    rfl
  · intro j lo hi
    omega
  · intros
    rfl

theorem copyLoop {base stop : Word} {i n : Nat} {s : State}
    (loan : CopyLoan base i n s) (away : ∀ k : Fin words.length, site base k.val ≠ stop) :
    ∃ t, Chain (step base stop) s (copyTrace base (reg s.cpu 6) (reg s.cpu 1) i n) t ∧
      CopyResult base i n s t := by
  induction n generalizing i s with
  | zero => exact copyExit loan away
  | succ n ih =>
    let u := copiedOne base s
    have cursor : reg s.cpu 8 = BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (show i < 2^64 from loan.index ▸ (reg s.cpu 8).isLt)] using loan.index
    have valid : (reg s.cpu 8).toNat < (reg s.cpu 5).toNat := by
      rw [loan.index, loan.length]
      omega
    have read := loan.readable i (by omega) (by omega)
    have write := loan.writable i (by omega) (by omega)
    have apart := loan.codeApart i (by omega) (by omega)
    have readable : s.cpu.mem.canRead (reg s.cpu 6 + reg s.cpu 8) 1 = true := by
      rw [cursor]
      exact read
    have writable : s.cpu.mem.canWrite (reg s.cpu 1 + reg s.cpu 8) 1 = true := by
      rw [cursor]
      exact write
    have separated : ∀ j < 288, reg s.cpu 1 + reg s.cpu 8 ≠ offset base j := by
      rw [cursor]
      exact apart
    have iteration := copyOne loan.pc loan.live loan.image away valid readable writable separated
    have iterate : Chain (step base stop) s
        (copyIteration base (offset (reg s.cpu 6) i) (offset (reg s.cpu 1) i)) u := by
      rw [cursor] at iteration
      exact iteration
    have registers (r : BitVec 5) (a : r ≠ 7#5) (b : r ≠ 8#5) :
        reg u.cpu r = reg s.cpu r := by
      simp [u, copiedOne, State.setPC, State.setMem, State.setPState, State.readReg64,
        State.writeReg64, RegFile.read, RegFile.write, a, b]
    have sameSource : reg u.cpu 6 = reg s.cpu 6 := registers 6 (by decide) (by decide)
    have sameTarget : reg u.cpu 1 = reg s.cpu 1 := registers 1 (by decide) (by decide)
    have memory : u.cpu.mem = s.cpu.mem.write8 (offset (reg s.cpu 1) i)
        (s.cpu.mem.read8 (offset (reg s.cpu 6) i)) := by
      change s.cpu.mem.write8 (reg s.cpu 1 + reg s.cpu 8)
        (s.cpu.mem.read8 (reg s.cpu 6 + reg s.cpu 8)) = _
      rw [cursor]
      rfl
    have perms : u.cpu.mem.perm = s.cpu.mem.perm := by
      rw [memory]
      funext address
      exact permUnchanged _ _ _ _
    have image : Image base u.cpu.mem := by
      rw [memory]
      exact preserveImage loan.image apart _
    have nextLoan : CopyLoan base (i+1) n u := by
      refine ⟨?_, ?_, rfl, loan.live, image, ?_, ?_, ?_, ?_, ?_⟩
      · change (reg s.cpu 8 + 1).toNat = i+1
        have bound := (reg s.cpu 5).isLt
        rw [BitVec.toNat_add, loan.index]
        change (i + 1) % (2^64) = i+1
        exact Nat.mod_eq_of_lt (by rw [loan.length] at bound; omega)
      · rw [registers 5 (by decide) (by decide), loan.length]
        omega
      · intro j lower upper
        rw [memory, sameSource]
        exact readPermPreserved _ _ _ _ _ (loan.readable j (by omega) (by omega))
      · intro j lower upper
        rw [writePermUnchanged perms, sameTarget]
        exact loan.writable j (by omega) (by omega)
      · intro j k lower order upper
        rw [sameSource, sameTarget]
        exact loan.sourceAhead j k (by omega) order (by omega)
      · intro j lower upper k hk
        rw [sameTarget]
        exact loan.codeApart j (by omega) (by omega) k hk
      · intro j k jlo jhi klo khi eq
        rw [sameTarget] at eq
        exact loan.targetDistinct j k (by omega) (by omega) (by omega) (by omega) eq
    obtain ⟨t, remaining, facts⟩ := ih nextLoan
    rw [sameSource, sameTarget] at remaining
    refine ⟨t, chainAppend iterate remaining, facts.pc, facts.live, facts.image, ?_, ?_, ?_,
      facts.outside, facts.permissions.trans perms, ?_, ?_, ?_, ?_⟩
    · rw [facts.index]
      omega
    · intro r ha hb
      exact (facts.preservedRegs r ha hb).trans (registers r ha hb)
    · have shell := congrArg (fun cpu : CPU =>
        {cpu with regs := s.cpu.regs, pc := s.cpu.pc, pstate := s.cpu.pstate, mem := s.cpu.mem}) facts.core
      exact shell.trans (by cases s; rfl)
    · intro r h
      have n7 : r ≠ 7#5 := by rintro rfl; contradiction
      have n8 : r ≠ 8#5 := by rintro rfl; contradiction
      rw [facts.saved r h]
      simp [u, copiedOne, State.setPC, State.setMem, State.setPState, State.writeReg64,
        RegFile.read, RegFile.write, n7, n8]
    · intro q n allowed
      apply facts.readGrants
      rw [memory]
      exact readPermPreserved _ _ _ _ _ allowed
    · intro j lower upper
      by_cases h : j = i
      · subst j
        have unchanged := facts.unchanged (offset (reg s.cpu 1) i) (fun k klo khi same => by
          rw [sameTarget] at same
          have := loan.targetDistinct i k (by omega) (by omega) (by omega) (by omega) same
          omega)
        rw [unchanged, memory, readWritten]
      · have copied := facts.copied j (by omega) (by omega)
        rw [sameSource, sameTarget, memory, readUnchanged] at copied
        · exact copied
        · exact loan.sourceAhead j i (by omega) lower upper
    · intro address unchanged
      rw [facts.unchanged address (fun j lo hi => by
        rw [sameTarget]
        exact unchanged j (by omega) (by omega)), memory]
      exact readUnchanged _ _ _ _ (unchanged i (by omega) (by omega))

theorem initialCopyLoan {base block : Word} {taken n : Nat} {s : State}
    (pc : s.cpu.pc = site base 38) (live : s.cpu.status = .Running)
    (image : Image base s.cpu.mem)
    (i : reg s.cpu 8 = 0) (len : (reg s.cpu 5).toNat = n)
    (src : reg s.cpu 6 = offset block taken) (dst : reg s.cpu 1 = block)
    (positive : 0 < taken) (within : taken + n ≤ Quic.Reference.CrxCompact.capacity)
    (valid : (Region.mk block Quic.Reference.CrxCompact.capacity).Valid)
    (validCode : (Region.mk base 288).Valid)
    (separate : (Region.mk block Quic.Reference.CrxCompact.capacity).Disjoint ⟨base, 288⟩)
    (read : s.cpu.mem.canRead block Quic.Reference.CrxCompact.capacity = true)
    (write : s.cpu.mem.canWrite block Quic.Reference.CrxCompact.capacity = true) :
    CopyLoan base 0 n s := by
  have extent : block.toNat + Quic.Reference.CrxCompact.capacity ≤ 2^64 := valid
  refine ⟨?_, by simpa only [Nat.zero_add] using len, pc, live, image, ?_, ?_, ?_, ?_, ?_⟩
  · rw [i]
    rfl
  · intro j _ hi
    rw [src, offsetAdd]
    exact readSubset _ _ _ _ _ (by omega) read
  · intro j _ hi
    rw [dst]
    exact writeSubset _ _ _ _ _ (by omega) write
  · intro j k _ order hi eq
    rw [src, dst, offsetAdd] at eq
    have eqNat := congrArg BitVec.toNat eq
    rw [offsetNat block _ (by omega), offsetNat block _ (by omega)] at eqNat
    omega
  · intro j _ hi k hk eq
    rw [dst] at eq
    have blockFit : (Region.mk block Quic.Reference.CrxCompact.capacity).Contains (offset block j) :=
      fitContains (offsetFits _ valid j 1 (by change j + 1 ≤ Quic.Reference.CrxCompact.capacity; omega) (by decide) .write)
    have codeFit : (Region.mk base 288).Contains (offset base k) :=
      fitContains (offsetFits _ validCode k 1 (by change k + 1 ≤ 288; omega) (by decide) .fetch)
    exact separate _ blockFit (eq ▸ codeFit)
  · intro j k _ jhi _ khi eq
    rw [dst] at eq
    have eqNat := congrArg BitVec.toNat eq
    rw [offsetNat block _ (by omega), offsetNat block _ (by omega)] at eqNat
    omega

end Quic.CrxCompact.ARM64

import Proofs.QuicLayoutARM64Fetch
import Proofs.QuicLayoutArithmetic

namespace Quic.Layout.ARM64

open Arm64 Registered
open Quic.Baseline (Address)

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private theorem addAt (base : Address) (n : Nat) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 n) :
    s.advancePC.pc = base + BitVec.ofNat 64 (n + 4) := by
  simp only [State.advancePC, State.setPC, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem regRewrite (s : State) (d r : BitVec 5) (v : Address) :
    ((s.writeReg64 (.gpr d) v).advancePC).readReg64 (.gpr r) =
      if d = 31#5 then s.readReg64 (.gpr r)
      else if d = r then v else s.readReg64 (.gpr r) := by
  by_cases hd : d = 31#5
  · simp [State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, hd]
  · by_cases h : d = r
    · subst r
      simp [State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, hd]
    · simp [State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, hd, h, Ne.symm h]

private theorem noCarryAdd (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

private theorem readZero (s : State) : s.readReg64 .xzr = 0 := rfl

/-- Evaluates the arithmetic block between validated input and the first store. -/
theorem calculatePrefix {base : Address} {s : State} {nconn nstream heapSize : Address}
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 312)
    (hs9 : s.readReg64 (.gpr 9#5) = nconn)
    (hs10 : s.readReg64 (.gpr 10#5) = nstream)
    (hs11 : s.readReg64 (.gpr 11#5) = heapSize) :
    ∃ trace t, BeforeReturn (program base) s trace t ∧ trace.length = 9 ∧
      t.pc = base + 348 ∧ t.mem = s.mem ∧ t.status = .Running ∧
      t.readReg64 (.gpr 0) = totalWord nconn nstream heapSize ∧
      t.readReg64 (.gpr 1) = streamWord nconn ∧
      t.readReg64 (.gpr 2) = heapWord nconn nstream ∧
      t.readReg64 (.gpr 3) = outputPtr s := by
  let a1 := (s.writeReg64 (.gpr 3) (outputPtr s)).advancePC
  let a2 := (a1.writeReg64 (.gpr 13) (2520)).advancePC
  let a3 := (a2.writeReg64 (.gpr 1) (nconn * 2520#64)).advancePC
  let a4 := (a3.writeReg64 (.gpr 1) (streamWord nconn)).advancePC
  let a5 := (a4.writeReg64 (.gpr 13) (352)).advancePC
  let a6 := (a5.writeReg64 (.gpr 2) (streamWord nconn + nstream * 352#64)).advancePC
  let a7 := (a6.writeReg64 (.gpr 2) (streamWord nconn + nstream * 352#64 + 63#64)).advancePC
  let a8 := (a7.writeReg64 (.gpr 2) (heapWord nconn nstream)).advancePC
  let a9 := (a8.writeReg64 (.gpr 0) (totalWord nconn nstream heapSize)).advancePC
  have p1 : a1.pc = base + 316 :=
    addAt base 312 (s.writeReg64 (.gpr 3) (outputPtr s)) pc
  have h1 : BeforeReturn (program base) s [observe s (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 2) .LSL 0)] a1 := by
    apply BeforeReturn.atWord ⟨78, by decide⟩ (by exact code) (by exact running) pc
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a1]
      simp [Program.evalInst, execInstWithSvc, evalLogical, shiftVal, State.readReg, State.writeReg, outputPtr, shift64, readZero]
  have p2 : a2.pc = base + 320 :=
    addAt base 316 (a1.writeReg64 (.gpr 13) (2520)) p1
  have h2 : BeforeReturn (program base) a1 [observe a1 (.moveWide .W64 .MOVZ (.gpr 13) 2520 0)] a2 := by
    apply BeforeReturn.atWord ⟨79, by decide⟩ (by exact code) (by exact running) p1
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a2]
      rfl
  have p3 : a3.pc = base + 324 :=
    addAt base 320 (a2.writeReg64 (.gpr 1) (nconn * 2520#64)) p2
  have h3 : BeforeReturn (program base) a2 [observe a2 (.dataProc3 .W64 .MADD (.gpr 1) (.gpr 9) (.gpr 13) .xzr)] a3 := by
    apply BeforeReturn.atWord ⟨80, by decide⟩ (by exact code) (by exact running) p2
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a3]
      change _ = _
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, hs9, regRewrite]
      all_goals simp only [a8, a7, a6, a5, a4, a3, a2, a1, regRewrite, BitVec.reduceEq, if_true, if_false, readZero, BitVec.zero_add, hs9, hs10, hs11, BitVec.add_comm]
      all_goals first | rfl | rw [show (0 : Address) + nconn * 2520 = nconn * 2520#64 from BitVec.zero_add _]
  have p4 : a4.pc = base + 328 :=
    addAt base 324 (a3.writeReg64 (.gpr 1) (streamWord nconn)) p3
  have h4 : BeforeReturn (program base) a3 [observe a3 (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 1480 false)] a4 := by
    apply BeforeReturn.atWord ⟨81, by decide⟩ (by exact code) (by exact running) p3
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a4]
      simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, shiftVal, shift64, State.readReg, State.writeReg, streamWord, regRewrite, BitVec.add_comm]
      all_goals simp only [a8, a7, a6, a5, a4, a3, a2, a1, regRewrite, BitVec.reduceEq, if_true, if_false, readZero, BitVec.zero_add, hs9, hs10, hs11, BitVec.add_comm]
      all_goals first | rfl | rw [show (0 : Address) + nconn * 2520 = nconn * 2520#64 from BitVec.zero_add _]
  have p5 : a5.pc = base + 332 :=
    addAt base 328 (a4.writeReg64 (.gpr 13) (352)) p4
  have h5 : BeforeReturn (program base) a4 [observe a4 (.moveWide .W64 .MOVZ (.gpr 13) 352 0)] a5 := by
    apply BeforeReturn.atWord ⟨82, by decide⟩ (by exact code) (by exact running) p4
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a5]
      rfl
  have p6 : a6.pc = base + 336 :=
    addAt base 332 (a5.writeReg64 (.gpr 2) (streamWord nconn + nstream * 352#64)) p5
  have h6 : BeforeReturn (program base) a5 [observe a5 (.dataProc3 .W64 .MADD (.gpr 2) (.gpr 10) (.gpr 13) (.gpr 1))] a6 := by
    apply BeforeReturn.atWord ⟨83, by decide⟩ (by exact code) (by exact running) p5
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a6]
      simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, hs10, regRewrite]
      all_goals simp only [a8, a7, a6, a5, a4, a3, a2, a1, regRewrite, BitVec.reduceEq, if_true, if_false, readZero, BitVec.zero_add, hs9, hs10, hs11, BitVec.add_comm]
      all_goals first | rfl | rw [show (0 : Address) + nconn * 2520 = nconn * 2520#64 from BitVec.zero_add _]
  have p7 : a7.pc = base + 340 :=
    addAt base 336 (a6.writeReg64 (.gpr 2) (streamWord nconn + nstream * 352#64 + 63#64)) p6
  have h7 : BeforeReturn (program base) a6 [observe a6 (.addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 63 false)] a7 := by
    apply BeforeReturn.atWord ⟨84, by decide⟩ (by exact code) (by exact running) p6
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a7]
      simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, shiftVal, shift64, State.readReg, State.writeReg, regRewrite, BitVec.add_assoc, BitVec.add_comm, noCarryAdd]
      all_goals simp only [a8, a7, a6, a5, a4, a3, a2, a1, regRewrite, BitVec.reduceEq, if_true, if_false, readZero, BitVec.zero_add, hs9, hs10, hs11, BitVec.add_comm]
      all_goals first | rfl | rw [show (0 : Address) + nconn * 2520 = nconn * 2520#64 from BitVec.zero_add _]
  have p8 : a8.pc = base + 344 :=
    addAt base 340 (a7.writeReg64 (.gpr 2) (heapWord nconn nstream)) p7
  have h8 : BeforeReturn (program base) a7 [observe a7 (.logicalImm .W64 .AND (.gpr 2) (.gpr 2) 0xffffffffffffffc0)] a8 := by
    apply BeforeReturn.atWord ⟨85, by decide⟩ (by exact code) (by exact running) p7
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a8]
      rfl
  have p9 : a9.pc = base + 348 :=
    addAt base 344 (a8.writeReg64 (.gpr 0) (totalWord nconn nstream heapSize)) p8
  have h9 : BeforeReturn (program base) a8 [observe a8 (.addSubShift .W64 .ADD (.gpr 0) (.gpr 2) (.gpr 11) .LSL 0)] a9 := by
    apply BeforeReturn.atWord ⟨86, by decide⟩ (by exact code) (by exact running) p8
    · decide +kernel
    · intro r h
      cases h
    · dsimp only [a9]
      simp [Program.evalInst, execInstWithSvc, evalAddSub, noCarryAdd, shiftVal, shift64, State.readReg, State.writeReg, totalWord, hs11, regRewrite, BitVec.add_comm]
      all_goals simp only [a8, a7, a6, a5, a4, a3, a2, a1, regRewrite, BitVec.reduceEq, if_true, if_false, readZero, BitVec.zero_add, hs9, hs10, hs11, BitVec.add_comm]
      all_goals first | rfl | rw [show (0 : Address) + nconn * 2520 = nconn * 2520#64 from BitVec.zero_add _]
  refine ⟨_, a9, h1.join (h2.join (h3.join (h4.join (h5.join (h6.join (h7.join (h8.join (h9)))))))), rfl, p9, rfl, running, ?_, ?_, ?_, ?_⟩
  all_goals simp only [a9, a8, a7, a6, a5, a4, a3, a2, a1, regRewrite, BitVec.reduceEq, if_true, if_false]

private theorem write8_perm (m : Memory) (p a : Address) (b : BitVec 8) :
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

theorem write64_perm (m : Memory) (p a x : Address) :
    (m.write64 p x).perm a = m.perm a := by
  simp only [Memory.write64, write8_perm]

private theorem write64_allPerm (m : Memory) (p a x : Address) (f : Option Perm → Bool) (n : Nat) :
    (m.write64 p x).allPerm f a n = m.allPerm f a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.allPerm, write64_perm]
    rw [ih]

theorem write64_canWrite (m : Memory) (p a x : Address) (n : Nat) :
    (m.write64 p x).canWrite a n = m.canWrite a n :=
  write64_allPerm m p a x _ n

theorem stableCell (m : Memory) (p a value : Address)
    (apart : ∀ i, i < 8 → a ≠ p + BitVec.ofNat 64 i) :
    (m.write64 p value).cells a = m.cells a := by
  have h0 := apart 0 (by decide)
  have h1 := apart 1 (by decide)
  have h2 := apart 2 (by decide)
  have h3 := apart 3 (by decide)
  have h4 := apart 4 (by decide)
  have h5 := apart 5 (by decide)
  have h6 := apart 6 (by decide)
  have h7 := apart 7 (by decide)
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

private theorem wordStore (base : Address) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]


private theorem preserveImage {base p v : Address} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i j, i < 392 → j < 8 → base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    HasImage base (m.write64 p v) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (hj : j < 4) : (m.write64 p v).cells (a + BitVec.ofNat 64 j) =
      m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 98 := i.isLt
    exact apart (4 * i.val + j) k (by omega) hk
  change a.toNat % 4 = 0 ∧ (m.write64 p v).canExec a 4 = true ∧ (m.write64 p v).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, write64_allPerm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

private theorem memReg (s : State) (r : Reg) (x : Address) :
    ((s.writeReg64 r x).advancePC).mem = s.mem := by
  cases r <;> rfl

private theorem memStore (s : State) (m : Memory) : ((s.setMem m).advancePC).mem = m := rfl

private theorem regStore (s : State) (m : Memory) (r : Reg) :
    ((s.setMem m).advancePC).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

/-- The four publication stores and the return retire from the linked image. -/
theorem publishSuffix {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 348)
    (writable : ∀ i, i ∈ ([0, 8, 16, 24] : List Nat) →
      s.mem.canWrite (s.readReg64 (.gpr 3) + BitVec.ofNat 64 i) 8 = true)
    (apart : ∀ i j, i < 392 → j < 32 →
      base + BitVec.ofNat 64 i ≠ s.readReg64 (.gpr 3) + BitVec.ofNat 64 j) :
    ∃ trace t, Scoped base s trace t ∧ trace.length = 7 ∧
      t.mem = Memory.write64
        (Memory.write64
          (Memory.write64
            (s.mem.write64 (s.readReg64 (.gpr 3) + 0) (s.readReg64 (.gpr 0)))
            (s.readReg64 (.gpr 3) + 8) 1480)
          (s.readReg64 (.gpr 3) + 16) (s.readReg64 (.gpr 1)))
        (s.readReg64 (.gpr 3) + 24) (s.readReg64 (.gpr 2)) ∧
      t.pc = s.readReg64 (.gpr 30) ∧ t.readReg64 (.gpr 0) = 0 ∧
      t.status = .Running ∧ t.sp = s.sp := by
  let out := s.readReg64 (.gpr 3)
  have writeApart (off : Nat) (ho : off ≤ 24) (i j : Nat) (hi : i < 392) (hj : j < 8) :
      base + BitVec.ofNat 64 i ≠ (out + BitVec.ofNat 64 off) + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact apart i (off + j) hi (by omega)
  let b1 := (s.setMem (s.mem.write64 (out + 0) (s.readReg64 (.gpr 0)))).advancePC
  have p1 : b1.pc = base + 352 := addAt base 348 _ pc
  have c1 : HasImage base b1.mem :=
    preserveImage code (writeApart 0 (by decide))
  have h1 : BeforeReturn (program base) s [observe s (.str .X64 (.gpr 0) (.Offset (.gpr 3) 0))] b1 := by
    apply BeforeReturn.atWord ⟨87, by decide⟩ code (by exact running) pc
    · decide +kernel
    · intro r h
      cases h
    · have allow : s.mem.canWrite (s.readReg64 (.gpr 3) + 0) 8 = true := by
        simpa only [out, memReg, memStore, regStore, regRewrite, BitVec.reduceEq, if_true, if_false, write64_canWrite] using writable 0 (by decide)
      simpa only [b1, out, memReg, memStore, regStore, regRewrite, BitVec.reduceEq, if_true, if_false] using wordStore base s 0 3 0 allow
  let b2 := (b1.writeReg64 (.gpr 13) 1480).advancePC
  have p2 : b2.pc = base + 356 := addAt base 352 _ p1
  have c2 : HasImage base b2.mem := c1
  have h2 : BeforeReturn (program base) b1 [observe b1 (.moveWide .W64 .MOVZ (.gpr 13) 1480 0)] b2 := by
    apply BeforeReturn.atWord ⟨88, by decide⟩ c1 (by exact running) p1
    · decide +kernel
    · intro r h
      cases h
    · rfl
  let b3 := (b2.setMem (b2.mem.write64 (out + 8) (1480))).advancePC
  have p3 : b3.pc = base + 360 := addAt base 356 _ p2
  have c3 : HasImage base b3.mem :=
    preserveImage c2 (writeApart 8 (by decide))
  have h3 : BeforeReturn (program base) b2 [observe b2 (.str .X64 (.gpr 13) (.Offset (.gpr 3) 8))] b3 := by
    apply BeforeReturn.atWord ⟨89, by decide⟩ c2 (by exact running) p2
    · decide +kernel
    · intro r h
      cases h
    · have allow : b2.mem.canWrite (b2.readReg64 (.gpr 3) + 8) 8 = true := by
        simpa only [out, memReg, memStore, regStore, regRewrite, BitVec.reduceEq, if_true, if_false, b1, b2, write64_canWrite] using writable 8 (by decide)
      simpa only [b3, out, memReg, memStore, regStore, regRewrite, BitVec.reduceEq, if_true, if_false, b1, b2] using wordStore base b2 13 3 8 allow
  let b4 := (b3.setMem (b3.mem.write64 (out + 16) (s.readReg64 (.gpr 1)))).advancePC
  have p4 : b4.pc = base + 364 := addAt base 360 _ p3
  have c4 : HasImage base b4.mem :=
    preserveImage c3 (writeApart 16 (by decide))
  have h4 : BeforeReturn (program base) b3 [observe b3 (.str .X64 (.gpr 1) (.Offset (.gpr 3) 16))] b4 := by
    apply BeforeReturn.atWord ⟨90, by decide⟩ c3 (by exact running) p3
    · decide +kernel
    · intro r h
      cases h
    · have allow : b3.mem.canWrite (b3.readReg64 (.gpr 3) + 16) 8 = true := by
        simpa only [out, memReg, memStore, regStore, regRewrite, BitVec.reduceEq, if_true, if_false, b1, b2, b3, write64_canWrite] using writable 16 (by decide)
      simpa only [b4, out, memReg, memStore, regStore, regRewrite, BitVec.reduceEq, if_true, if_false, b1, b2, b3] using wordStore base b3 1 3 16 allow
  let b5 := (b4.setMem (b4.mem.write64 (out + 24) (s.readReg64 (.gpr 2)))).advancePC
  have p5 : b5.pc = base + 368 := addAt base 364 _ p4
  have c5 : HasImage base b5.mem :=
    preserveImage c4 (writeApart 24 (by decide))
  have h5 : BeforeReturn (program base) b4 [observe b4 (.str .X64 (.gpr 2) (.Offset (.gpr 3) 24))] b5 := by
    apply BeforeReturn.atWord ⟨91, by decide⟩ c4 (by exact running) p4
    · decide +kernel
    · intro r h
      cases h
    · have allow : b4.mem.canWrite (b4.readReg64 (.gpr 3) + 24) 8 = true := by
        simpa only [out, memReg, memStore, regStore, regRewrite, BitVec.reduceEq, if_true, if_false, b1, b2, b3, b4, write64_canWrite] using writable 24 (by decide)
      simpa only [b5, out, memReg, memStore, regStore, regRewrite, BitVec.reduceEq, if_true, if_false, b1, b2, b3, b4] using wordStore base b4 2 3 24 allow
  let b6 := (b5.writeReg64 (.gpr 0) 0).advancePC
  have p6 : b6.pc = base + 372 := addAt base 368 _ p5
  have c6 : HasImage base b6.mem := c5
  have h6 : BeforeReturn (program base) b5 [observe b5 (.moveWide .W64 .MOVZ (.gpr 0) 0 0)] b6 := by
    apply BeforeReturn.atWord ⟨92, by decide⟩ c5 (by exact running) p5
    · decide +kernel
    · intro r h
      cases h
    · rfl
  let t := b6.setPC (b6.readReg64 (.gpr 30))
  have ret : Scoped base b6 [observe b6 (.ret (.gpr 30))] t :=
    Scoped.retWord ⟨93, by decide⟩ c6 running p6 (by decide +kernel)
  refine ⟨_, t, (h1.join (h2.join (h3.join (h4.join (h5.join h6))))).thenScoped ret,
    rfl, rfl, ?_, ?_, running, rfl⟩
  · simp [t, b6, b5, b4, b3, b2, b1, State.setPC, State.setMem, State.advancePC,
      State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  · rfl

/-- Given the validated counts, the ARM64 leaf computes and publishes the
four result words before returning. -/
theorem successfulSuffix {base : Address} {s : State} {nconn nstream heapSize : Address}
    (code : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 312)
    (region : (Quic.Baseline.Region.mk base armImage.length).Valid)
    (connections : s.readReg64 (.gpr 9) = nconn)
    (streams : s.readReg64 (.gpr 10) = nstream)
    (capacity : s.readReg64 (.gpr 11) = heapSize)
    (writable : ∀ i, i ∈ ([0, 8, 16, 24] : List Nat) →
      s.mem.canWrite (outputPtr s + BitVec.ofNat 64 i) 8 = true)
    (apart : ∀ i j, i < 392 → j < 32 →
      base + BitVec.ofNat 64 i ≠ outputPtr s + BitVec.ofNat 64 j) :
    ∃ trace t, Scoped base s trace t ∧ trace.length = 16 ∧
      t.mem = Memory.write64
        (Memory.write64
          (Memory.write64
            (s.mem.write64 (outputPtr s + 0) (totalWord nconn nstream heapSize))
            (outputPtr s + 8) 1480)
          (outputPtr s + 16) (streamWord nconn))
        (outputPtr s + 24) (heapWord nconn nstream) ∧
      t.readReg64 (.gpr 0) = 0 ∧ WritePorts (outputPtr s) trace := by
  obtain ⟨pre, mid, path, length, position, unchanged, midRunning, total, stream, heap, out⟩ :=
    calculatePrefix code running pc connections streams capacity
  obtain ⟨post, t, tail, tailLength, writes, _, status, _, _⟩ :=
    publishSuffix (base := base) (s := mid) (by rw [unchanged]; exact code) midRunning position
      (by simpa only [unchanged, out] using writable) (by simpa only [out] using apart)
  refine ⟨pre ++ post, t, path.thenScoped tail, ?_, ?_, status, ?_⟩
  · simp [length, tailLength]
  · simpa only [unchanged, out, total, stream, heap] using writes
  · have midNat : mid.pc.toNat = base.toNat + 348 := by
      rw [position, ← show BitVec.ofNat 64 348 = 348 from rfl, offsetNat _ region (by decide)]
    have noStores := path.noWritesOutsideStores midRunning region (Or.inl (Nat.le_of_eq midNat))
    have stores := tail.afterFirstStore position region
    rw [out] at stores
    exact (noStores.ports _).append stores

end Quic.Layout.ARM64

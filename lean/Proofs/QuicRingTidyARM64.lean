import Expected.QuicRingTidyARM64Trace
import Std.Tactic.BVDecide
import Proofs.QuicRingTidyReference
import Proofs.QuicRingTidyLinked

namespace Quic.RingTidy.ARM64

open Arm64

set_option linter.unusedSimpArgs false

theorem decode_image : DecodeExpected := by
  unfold DecodeExpected
  decide +kernel

theorem fetch_instruction : FetchExpected := by
  intro base memory loaded i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atIndex := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atIndex
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atIndex
    exact Option.some.inj atIndex
  unfold Program.fetchMem atSite
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

private theorem wordLoad (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canRead (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) off)) s =
      (s.writeReg64 (.gpr d) (s.mem.read64 (s.readReg64 (.gpr b) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.readSized, allowed, State.writeReg]

private theorem atFetch (base : Word) (s : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (pc : s.pc = atSite base i.val) :
    (program base).fetchMem s.mem s.pc =
      some (instructions[i.val]'(by exact i.isLt)) := by
  rw [pc]
  exact fetch_instruction base s.mem loaded i

theorem enter_reads : EntryExpected := by
  intro base s pc running loaded read
  let a := (s.writeReg64 (.gpr 2) (word s 0)).advancePC
  let b := (a.writeReg64 (.gpr 3) (word s 8)).advancePC
  have read0 := read 0 (by simp)
  have read8 := read 8 (by simp)
  have read16 := read 16 (by simp)
  have ea : (program base).evalInst (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 0) 0)) s = a :=
    wordLoad base _ _ _ _ read0
  have eb : (program base).evalInst (.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 0) 8)) a = b := by
    rw [wordLoad base _ _ _ _ (by simpa [a, word, metadata, reg, State.readReg64,
      State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write] using read8)]
    simp [a, b, word, metadata, reg, State.readReg64, State.writeReg64, State.advancePC,
      State.setPC, RegFile.read, RegFile.write]
  have ec : (program base).evalInst (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 16)) b =
      enter s := by
    rw [wordLoad base _ _ _ _ (by simpa [a, b, word, metadata, reg, State.readReg64,
      State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write] using read16)]
    simp [a, b, enter, word, metadata, reg, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc]
  have fa := atFetch base s ⟨0, by decide⟩ loaded (by simpa [atSite] using pc)
  have fb := atFetch base a ⟨1, by decide⟩ (by exact loaded) (by simp [a, State.advancePC, State.writeReg64, pc, atSite])
  have fc := atFetch base b ⟨2, by decide⟩ (by exact loaded) (by simp [a, b, State.advancePC, State.writeReg64, pc, atSite, BitVec.add_assoc])
  have events := Fetched.next running fa ea
    (Fetched.next (by exact running) fb eb (Fetched.next (by exact running) fc ec (.done _)))
  simpa [instructions, observe, pc, a, b, State.advancePC, State.setPC, State.readReg64,
    State.writeReg64, reg, metadata, RegFile.read, RegFile.write, BitVec.add_assoc] using events

private theorem siteAdd (base : Word) (i j : Nat) :
    atSite base i + BitVec.ofNat 64 (4 * j) = atSite base (i + j) := by
  rw [atSite, atSite, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

private theorem fetchedOne (base : Word) (s t : State) (i : Fin words.length)
    (loaded : HasImage base s.mem) (pc : s.pc = atSite base i.val)
    (running : s.status = .Running)
    (result : (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = t) :
    Fetched (program base) [observe s (instructions[i.val]'(by exact i.isLt))] s t :=
  .next running (atFetch base s i loaded pc) result (.done _)

private theorem fetchedAppend {p : Program} {a b : List TraceEvent} {s t u : State} :
    Fetched p a s t → Fetched p b t u → Fetched p (a ++ b) s u := by
  intro first second
  induction first with
  | done => exact second
  | next active decode exec _ ih => exact .next active decode exec (ih second)

private theorem addWord (u v : Word) : (AddWithCarry64 u v false).1 = u + v := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm]

private theorem testLive (v : Word) (old : PState) :
    (liveFlags v old).z = !v.getLsbD 24 := by
  change (v &&& 0x1000000#64 == 0#64) = !v.getLsbD 24
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  have mask (i : Nat) (hi : i < 64) : (0x1000000#64).getLsbD i = decide (24 = i) := by
    rw [show 0x1000000#64 = BitVec.ofNat 64 (2^24) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    simp [hi]
  cases h : v.getLsbD 24
  · simp only [Bool.not_false, iff_true]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases e : 24 = i
    · subst i; simpa only [decide_true, Bool.and_true] using h
    · simp [e]
  · simp only [Bool.not_true, Bool.false_eq_true, iff_false]
    intro z
    have eq := congrArg (fun x : Word => x.getLsbD 24) z
    change (v &&& 0x1000000#64).getLsbD 24 = (0#64).getLsbD 24 at eq
    rw [BitVec.getLsbD_and, h, mask 24 (by decide), BitVec.getLsbD_zero] at eq
    simp at eq

set_option maxHeartbeats 2000000 in
theorem probe_record : ProbeExpected := by
  intro base s pc running loaded read
  let next (i : Nat) (q : State) := q.setPC (atSite base i)
  by_cases empty : reg s 4 = 0
  · have raw : s.readReg64 (.gpr 4#5) = 0#64 := empty
    have e : (program base).evalInst (instructions[3]'(by decide)) s = next 14 s := by
      change (program base).evalInst (.cbz .W64 false (.gpr 4) 44) s = _
      simp [Program.evalInst, execInstWithSvc, State.readReg, next, raw, pc, atSite, BitVec.add_assoc,
        show atSite base 3 + 44 = atSite base 14 from siteAdd base 3 11]
    have step := fetchedOne base s (next 14 s) ⟨3, by decide⟩ loaded pc running e
    unfold probeTrace probe
    rw [if_pos empty, if_pos empty]
    simpa [observe, instructions, pc, next] using step
  have raw : s.readReg64 (.gpr 4#5) ≠ 0#64 := empty
  let a := next 4 s
  let b := next 5 (a.writeReg64 (.gpr 5) (reg s 3 <<< (7 : Nat)))
  let c := next 6 (b.writeReg64 (.gpr 5) (records s + (reg s 3 <<< (7 : Nat))))
  let d := next 7 (c.writeReg64 (.gpr 5) (recordInfo s))
  let e := next 8
    ((d.writeReg64 (.gpr 5) (recordInfo s &&& 0x1000000)).setPState (liveFlags (recordInfo s) s.pstate))
  have p3 : (program base).evalInst (instructions[3]'(by decide)) s = a := by
    change (program base).evalInst (.cbz .W64 false (.gpr 4) 44) s = _
    simp [Program.evalInst, execInstWithSvc, State.readReg, next, State.advancePC,
      raw, reg, a, pc, atSite, BitVec.add_assoc, show atSite base 3 + 4 = atSite base 4 from siteAdd base 3 1,
      State.setPC]
  have p4 : (program base).evalInst (instructions[4]'(by decide)) a = b := by
    change (program base).evalInst (.bitfield .W64 .UBFM (.gpr 5) (.gpr 3) 57 56) a = _
    have shift (v w : Word) : evalBitfield .W64 .UBFM v w 57 56 = w <<< (7 : Nat) := rfl
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, shift, a, b,
      State.advancePC, State.readReg64, RegFile.read, State.writeReg64, State.setPC, next, reg, atSite, BitVec.add_assoc,
      show atSite base 4 + 4 = atSite base 5 from siteAdd base 4 1]
  have p5 : (program base).evalInst (instructions[5]'(by decide)) b = c := by
    change (program base).evalInst (.addSubShift .W64 .ADD (.gpr 5) (.gpr 1) (.gpr 5) .LSL 0) b = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg, State.writeReg,
      addWord, shiftVal, shift64, a, b, c, next, atSite, BitVec.add_assoc, State.advancePC, State.writeReg64, State.readReg64, State.setPC,
      reg, records, RegFile.read, RegFile.write,
      show atSite base 5 + 4 = atSite base 6 from siteAdd base 5 1]
  have readC : c.mem.canRead (reg c 5 + 16) 8 = true := by
    simpa [infoAddress, a, b, c, next, reg, State.writeReg64, State.readReg64, State.setPC,
      RegFile.read, RegFile.write] using read empty
  have p6 : (program base).evalInst (instructions[6]'(by decide)) c = d := by
    change (program base).evalInst (.ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 5) 16)) c = _
    rw [wordLoad base _ _ _ _ readC]
    simp [a, b, c, d, next, records, reg, recordInfo, infoAddress, atSite, BitVec.add_assoc,
      State.advancePC, State.writeReg64, State.readReg64, State.setPC, RegFile.read, RegFile.write,
      show atSite base 6 + 4 = atSite base 7 from siteAdd base 6 1]
  have p7 : (program base).evalInst (instructions[7]'(by decide)) d = e := by
    change (program base).evalInst (.logicalImm .W64 .ANDS (.gpr 5) (.gpr 5) 0x1000000) d = _
    simp [Program.evalInst, execInstWithSvc, execLogicalImm, liveFlags, evalLogical,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPState,
      State.setPC, State.advancePC, a, b, c, d, e, next, RegFile.read, RegFile.write, atSite, BitVec.add_assoc,
      show atSite base 7 + 4 = atSite base 8 from siteAdd base 7 1]
  have p8 : (program base).evalInst (instructions[8]'(by decide)) e = probe base s := by
    change (program base).evalInst (.bCond .NE 24) e = _
    have z : e.pstate.z = !live s := testLive (recordInfo s) s.pstate
    unfold probe
    rw [if_neg empty]
    simp only [Program.evalInst, execInstWithSvc, ConditionHolds, z]
    cases casesLive : live s <;>
      simp [casesLive,
        e, d, c, b, a, next, State.setPC, State.setPState, State.advancePC, State.writeReg64,
        RegFile.write, atSite, BitVec.add_assoc] <;> funext i <;> split <;> simp_all
  have f3 := fetchedOne base s a ⟨3, by decide⟩ loaded pc running p3
  have f4 := fetchedOne base a b ⟨4, by decide⟩ loaded rfl running p4
  have f5 := fetchedOne base b c ⟨5, by decide⟩ loaded rfl running p5
  have f6 := fetchedOne base c d ⟨6, by decide⟩ loaded rfl running p6
  have f7 := fetchedOne base d e ⟨7, by decide⟩ loaded rfl running p7
  have f8 := fetchedOne base e (probe base s) ⟨8, by decide⟩ loaded rfl running p8
  have events := fetchedAppend f3 (fetchedAppend f4 (fetchedAppend f5
    (fetchedAppend f6 (fetchedAppend f7 f8))))
  unfold probeTrace
  rw [if_neg empty]
  simpa [observe, instructions, pc, a, b, c, d, e, next,
    infoAddress, records, reg, State.setPC, State.setPState, State.readReg64, State.writeReg64,
    RegFile.read, RegFile.write] using events

private theorem subWord (x y : Word) :
    (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

private theorem compareZero (head capacity : Word) :
    (compareFlags head capacity).z = decide (head = capacity) := by
  change ((AddWithCarry64 head (~~~capacity) true).1 == 0) = _
  rw [subWord]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  bv_decide

set_option maxHeartbeats 2000000 in
theorem retire_one : RetireExpected := by
  intro base s pc running loaded
  let next (i : Nat) (q : State) := q.setPC (atSite base i)
  let head := reg s 3 + 1
  let capacity := reg s 2
  let a := next 10 (s.writeReg64 (.gpr 4) (reg s 4 - 1))
  let b := next 11 (a.writeReg64 (.gpr 3) head)
  let c := next 12 (b.setPState (compareFlags head capacity))
  let d := next 13 (c.writeReg64 (.gpr 3) (wrappedHead (reg s 3) capacity))
  have p9 : (program base).evalInst (instructions[9]'(by decide)) s = a := by
    change (program base).evalInst (.addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 1 false) s = _
    have subOne (v : Word) : (AddWithCarry64 v 18446744073709551614#64 true).1 = v - 1#64 :=
      subWord v 1
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, State.writeReg64, State.readReg64, RegFile.read, subOne,
      a, next, reg, State.advancePC, State.setPC, pc,
      atSite, BitVec.add_assoc]
  have p10 : (program base).evalInst (instructions[10]'(by decide)) a = b := by
    change (program base).evalInst (.addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false) a = _
    simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      addWord, a, b, head, next, reg, State.advancePC, State.setPC, atSite, BitVec.add_assoc]
  have p11 : (program base).evalInst (instructions[11]'(by decide)) b = c := by
    change (program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 2) .LSL 0) b = _
    simp [Program.evalInst, execInstWithSvc, evalAddSub, State.readReg,
      State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      shiftVal, shift64, compareFlags, a, b, c, head, capacity, next, reg, State.advancePC,
      State.setPState, State.setPC, atSite, BitVec.add_assoc]
  have p12 : (program base).evalInst (instructions[12]'(by decide)) c = d := by
    change (program base).evalInst (.condSelect .W64 .CSEL (.gpr 3) .xzr (.gpr 3) .EQ) c = _
    simp [Program.evalInst, execInstWithSvc, State.readReg, State.writeReg, ConditionHolds,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, compareZero,
      wrappedHead, a, b, c, d, head, capacity, next, reg, State.advancePC,
      State.setPState, State.setPC, atSite, BitVec.add_assoc]
  have p13 : (program base).evalInst (instructions[13]'(by decide)) d = retire base s := by
    change (program base).evalInst (.b (-40)) d = _
    simp [Program.evalInst, execInstWithSvc, a, b, c, d, head, capacity, next, retire,
      State.writeReg64, RegFile.write, State.setPState, State.setPC, atSite, BitVec.add_assoc] <;>
      funext i <;> split <;> simp_all
  have f9 := fetchedOne base s a ⟨9, by decide⟩ loaded pc running p9
  have f10 := fetchedOne base a b ⟨10, by decide⟩ loaded rfl running p10
  have f11 := fetchedOne base b c ⟨11, by decide⟩ loaded rfl running p11
  have f12 := fetchedOne base c d ⟨12, by decide⟩ loaded rfl running p12
  have f13 := fetchedOne base d (retire base s) ⟨13, by decide⟩ loaded rfl running p13
  have events := fetchedAppend f9 (fetchedAppend f10 (fetchedAppend f11
    (fetchedAppend f12 f13)))
  simpa [retireTrace, observe, instructions, pc, a, b, c, d, next,
    State.setPC, State.setPState, State.writeReg64] using events

theorem wordStore (base : Word) (s : State) (d b : BitVec 5) (off : Word)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]

private theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 72 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 18 := i.isLt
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

/-- An eight-byte output store preserves every instruction word when the
output is separated from all 48 code bytes. -/
private theorem preserveImage64 {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ i, i < 8 → ∀ j, j < 72 → pointer + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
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


private theorem permWrite8 (m : Memory) (dst address : Word) (val : BitVec 8) :
    (m.write8 dst val).perm address = m.perm address := by
  by_cases same : address = dst
  · subst address
    cases bytes : m.cells dst with
    | none => simp [Memory.perm, Memory.rawPerm, Memory.write8, bytes, Perm.rwx]
    | some cell =>
      obtain ⟨p, _⟩ := cell
      cases p <;> simp [Memory.perm, Memory.rawPerm, Memory.write8, bytes, Perm.rwx]
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, same]

private theorem canWrite64 (m : Memory) (dst address val : Word) :
    (m.write64 dst val).canWrite address 8 = m.canWrite address 8 := by
  simp [Memory.canWrite, Memory.allPerm, Memory.write64, permWrite8]

set_option maxHeartbeats 2000000 in
theorem store_and_return : FinishExpected := by
  intro base s pc running loaded headSeparate countSeparate writeHead writeCount
  let next (i : Nat) (q : State) := q.setPC (atSite base i)
  let first := s.mem.write64 (metadata s + 8) (reg s 3)
  let last := first.write64 (metadata s + 16) (reg s 4)
  let a := next 15 (s.setMem first)
  let b := next 16 (a.setMem last)
  let c := next 17 (b.writeReg64 (.gpr 0) 0)
  have p14 : (program base).evalInst (instructions[14]'(by decide)) s = a := by
    change (program base).evalInst (.str .X64 (.gpr 3) (.Offset (.gpr 0) 8)) s = _
    rw [wordStore base _ _ _ _ writeHead]
    simp [a, first, next, reg, metadata, pc, State.advancePC, State.setMem, State.setPC,
      atSite, BitVec.add_assoc]
  have wa : a.mem.canWrite (a.readReg64 (.gpr 0) + 16) 8 = true := by
    change first.canWrite (metadata s + 16) 8 = true
    simpa only [first, canWrite64] using writeCount
  have p15 : (program base).evalInst (instructions[15]'(by decide)) a = b := by
    change (program base).evalInst (.str .X64 (.gpr 4) (.Offset (.gpr 0) 16)) a = _
    rw [wordStore base _ _ _ _ wa]
    simp [a, b, first, last, next, reg, metadata, State.readReg64, State.advancePC,
      State.setMem, State.setPC, atSite, BitVec.add_assoc]
  have p16 : (program base).evalInst (instructions[16]'(by decide)) b = c := by
    change (b.writeReg64 (.gpr 0) 0).advancePC = _
    simp [a, b, c, next, State.writeReg64, State.advancePC, State.setMem, State.setPC,
      atSite, BitVec.add_assoc]
  have p17 : (program base).evalInst (instructions[17]'(by decide)) c = finish s := by
    change c.setPC (c.readReg64 (.gpr 30)) = _
    simp [a, b, c, first, last, next, finish, reg, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, State.setMem, State.setPC]
  have imageA : HasImage base a.mem := preserveImage64 loaded headSeparate _
  have imageB : HasImage base b.mem := preserveImage64 imageA countSeparate _
  have f14 := fetchedOne base s a ⟨14, by decide⟩ loaded pc running p14
  have f15 := fetchedOne base a b ⟨15, by decide⟩ imageA rfl running p15
  have f16 := fetchedOne base b c ⟨16, by decide⟩ imageB rfl running p16
  have f17 := fetchedOne base c (finish s) ⟨17, by decide⟩ imageB rfl running p17
  have events := fetchedAppend f14 (fetchedAppend f15 (fetchedAppend f16 f17))
  simpa [finishTrace, observe, instructions, pc, a, b, c, next, metadata, reg,
    State.setPC, State.setMem, State.writeReg64, State.readReg64] using events

private theorem scanFrameTrans {a b c : State} (ab : ScanFrame a b) (bc : ScanFrame b c) :
    ScanFrame a c :=
  ⟨bc.memory.trans ab.memory, bc.running.trans ab.running, bc.metadata.trans ab.metadata,
    bc.records.trans ab.records, bc.capacity.trans ab.capacity, bc.stack.trans ab.stack,
    fun r hr => (bc.nonvolatile r hr).trans (ab.nonvolatile r hr), bc.vector.trans ab.vector,
    bc.syscallTrace.trans ab.syscallTrace, bc.platform.trans ab.platform⟩

private theorem probeReserved (base : Word) (s : State) :
    (probe base s).regs.read 31 = s.regs.read 31 := by
  unfold probe
  split <;> rfl

private theorem probeFrame (base : Word) (s : State) :
    ScanFrame s (probe base s) ∧ reg (probe base s) 3 = reg s 3 ∧
      reg (probe base s) 4 = reg s 4 := by
  unfold probe
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
    intro r h
    have apart : r ≠ 5#5 := by
      intro e
      simp [e] at h
    by_cases isZero : r = 31#5 <;>
      simp [reg, State.readReg64, State.writeReg64, State.setPC, State.setPState,
        RegFile.read, RegFile.write, apart, isZero]

private theorem retireFrame (base : Word) (s : State) :
    ScanFrame s (retire base s) ∧ reg (retire base s) 3 = wrappedHead (reg s 3) (reg s 2) ∧
      reg (retire base s) 4 = reg s 4 - 1 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩, rfl, rfl⟩
  intro r h
  have apart3 : r ≠ 3#5 := by intro e; simp [e] at h
  have apart4 : r ≠ 4#5 := by intro e; simp [e] at h
  by_cases isZero : r = 31#5 <;>
    simp [retire, reg, State.readReg64, State.writeReg64, State.setPC, State.setPState,
      RegFile.read, RegFile.write, apart3, apart4, isZero]

private theorem addressAtHead (s : State) :
    infoAddress s = slotInfoAddress s (reg s 3).toNat := by
  simp [infoAddress, slotInfoAddress, BitVec.ofNat_toNat]

private theorem liveAtHead (s : State) :
    live s = slotLive s (reg s 3).toNat := by
  simp only [live, recordInfo, slotLive, addressAtHead]

private theorem livePreserved {s t : State} (frame : ScanFrame s t) :
    slotLive t = slotLive s := by
  funext i
  simp only [slotLive, slotInfoAddress, frame.memory, frame.records]

private theorem infoPreserved {s t : State} (frame : ScanFrame s t) (i : Nat) :
    slotInfoAddress t i = slotInfoAddress s i := by
  simp only [slotInfoAddress, frame.records]

private theorem wrapNat (head capacity : Word) (inside : head.toNat < capacity.toNat) :
    (wrappedHead head capacity).toNat = advanceHead capacity.toNat head.toNat := by
  have inc : (head + 1#64).toNat = head.toNat + 1 := by
    have bound := capacity.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (head.toNat + 1) % (2 ^ 64) = _
    exact Nat.mod_eq_of_lt (by omega)
  unfold wrappedHead advanceHead
  by_cases wraps : head + 1#64 = capacity
  · have same := congrArg BitVec.toNat wraps
    rw [inc] at same
    simp only [if_pos wraps, if_pos same]
    rfl
  · have diff : head.toNat + 1 ≠ capacity.toNat := by
      rw [← inc]
      exact fun equal => wraps (BitVec.eq_of_toNat_eq equal)
    simp only [if_neg wraps, if_neg diff, inc]

private theorem advanceInside {capacity head : Nat} (inside : head < capacity) :
    advanceHead capacity head < capacity := by
  unfold advanceHead
  split <;> omega

private theorem subNat (n : Word) (nonzero : n ≠ 0) :
    (n - 1).toNat = n.toNat - 1 := by
  have positive : 0 < n.toNat :=
    Nat.pos_of_ne_zero (fun eq => nonzero (BitVec.eq_of_toNat_eq eq))
  have bound := n.isLt
  change (n - 1#64).toNat = _
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show 2 ^ 64 - 1 + n.toNat = 2 ^ 64 + (n.toNat - 1) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem maskedInfo (v : Word) :
    v &&& 0x1000000 = if v.getLsbD 24 then 0x1000000 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have power : (0x1000000 : Word) = BitVec.twoPow 64 24 := rfl
  rw [power, BitVec.getLsbD_and, BitVec.getLsbD_twoPow]
  by_cases same : 24 = i
  · subst i
    cases bit : v.getLsbD 24 <;> simp [bit]
  · simp [same, apply_ite (fun value : Word => value.getLsbD i)]

private theorem probeScratch (base : Word) (s : State) (nonzero : reg s 4 ≠ 0) :
    reg (probe base s) 5 = if live s then 0x1000000 else 0 := by
  unfold probe
  rw [if_neg nonzero]
  simp [reg, State.readReg64, State.writeReg64, State.setPC,
    State.setPState, RegFile.read, RegFile.write, live]
  exact maskedInfo (recordInfo s)

private theorem retireScratch (base : Word) (s : State) : reg (retire base s) 5 = reg s 5 := by
  simp [retire, reg, State.readReg64, State.writeReg64, State.setPC,
    State.setPState, RegFile.read, RegFile.write]

set_option maxHeartbeats 2500000 in
private theorem scan_scratch :
  ∀ (base : Word) (s : State), s.pc = atSite base 3 → s.status = .Running →
    HasImage base s.mem →
    (reg s 2).toNat ≤ maximumCapacity →
    (reg s 3).toNat < (reg s 2).toNat →
    (∀ i, i < (reg s 2).toNat → s.mem.canRead (slotInfoAddress s i) 8 = true) →
    let result := scan (slotLive s) (reg s 2).toNat (reg s 3).toNat (reg s 4).toNat
    ∃ events t, Fetched (program base) events s t ∧ t.pc = atSite base 14 ∧
      ScanFrame s t ∧ (reg t 3).toNat = result.1 ∧ (reg t 4).toNat = result.2.1 ∧
      events.length ≤ 11 * (reg s 4).toNat + 6 ∧
      events.filterMap (·.2.1) = result.2.2.map (fun i => (slotInfoAddress s i, 8)) ∧
      events.filterMap (·.2.2) = [] ∧
      events = scanTrace base (slotInfoAddress s) (slotLive s) (reg s 2).toNat
        (reg s 3).toNat (reg s 4).toNat ∧
      PublicScratch (reg s 4) (reg s 5) (reg t 5) ∧ t.regs.read 31 = s.regs.read 31 := by
  intro base s
  generalize countEq : (reg s 4).toNat = count
  induction count generalizing s with
  | zero =>
    intro pc running loaded upper inside read
    have empty : reg s 4 = 0 := BitVec.eq_of_toNat_eq countEq
    have pass := probe_record base s pc running loaded (fun nonzero => (nonzero empty).elim)
    obtain ⟨frame, head, count⟩ := probeFrame base s
    refine ⟨probeTrace base s, probe base s, pass, ?_, frame, ?_, ?_, ?_, ?_, ?_, ?_, ?_, probeReserved base s⟩
    · simp only [probe, if_pos empty, State.setPC]
    · simp only [head, scan]
    · simpa only [count, scan] using countEq
    · simp only [probeTrace, if_pos empty, List.length_cons, List.length_nil]
      omega
    · simp only [probeTrace, if_pos empty, scan, List.filterMap_cons_none, List.filterMap_nil, List.map_nil]
    · simp only [probeTrace, if_pos empty, List.filterMap_cons_none, List.filterMap_nil]
    · simp only [probeTrace, if_pos empty, scanTrace]
    · unfold PublicScratch probe
      rw [if_pos empty, if_pos empty]
      rfl
  | succ n ih =>
    intro pc running loaded upper inside read
    have nonempty : reg s 4 ≠ 0 := by
      intro e
      rw [e] at countEq
      change 0 = n + 1 at countEq
      omega
    have reading : s.mem.canRead (infoAddress s) 8 = true := by
      rw [addressAtHead]
      exact read (reg s 3).toNat inside
    have pass := probe_record base s pc running loaded (fun _ => reading)
    obtain ⟨frame, head, count⟩ := probeFrame base s
    have addresses : (probeTrace base s).filterMap (·.2.1) = [(infoAddress s, 8)] := by
      simp only [probeTrace, if_neg nonempty, List.filterMap_cons_none, List.filterMap_cons_some,
        List.filterMap_nil]
      rfl
    have writes : (probeTrace base s).filterMap (·.2.2) = [] := by
      simp only [probeTrace, if_neg nonempty, List.filterMap_cons_none, List.filterMap_nil]
    have length : (probeTrace base s).length = 6 := by
      simp only [probeTrace, if_neg nonempty, List.length_cons, List.length_nil]
    by_cases oldest : live s = true
    · have physical : slotLive s (reg s 3).toNat = true := (liveAtHead s).symm.trans oldest
      refine ⟨probeTrace base s, probe base s, pass, ?_, frame, ?_, ?_, ?_, ?_, writes, ?_, ?_, probeReserved base s⟩
      · simp only [probe, if_neg nonempty, oldest, if_true, State.setPC]
      · simp only [head, scan, physical, if_true]
      · simpa only [count, scan, physical, if_true] using countEq
      · omega
      · rw [addresses]
        simp only [scan, physical, if_true, List.map_cons, List.map_nil, addressAtHead]
      · simp only [probeTrace, if_neg nonempty, scanTrace, physical, if_true, addressAtHead]
      · unfold PublicScratch
        rw [if_neg nonempty, probeScratch base s nonempty, if_pos oldest]
        exact Or.inr rfl
    · have physical : slotLive s (reg s 3).toNat = false := by
        rw [← liveAtHead]
        simpa using oldest
      have retiredPC : (probe base s).pc = atSite base 9 := by
        simp only [probe, if_neg nonempty, if_neg oldest, State.setPC]
      have retirement := retire_one base (probe base s) retiredPC
        (frame.running.trans running) (frame.memory ▸ loaded)
      obtain ⟨retireStable, retireHead, retireCount⟩ := retireFrame base (probe base s)
      let step := retire base (probe base s)
      have stable : ScanFrame s step := scanFrameTrans frame retireStable
      have headEq : (reg step 3).toNat = advanceHead (reg s 2).toNat (reg s 3).toNat := by
        change (reg (retire base (probe base s)) 3).toNat = _
        rw [retireHead, head, frame.capacity, wrapNat _ _ inside]
      have countNext : (reg step 4).toNat = n := by
        change (reg (retire base (probe base s)) 4).toNat = _
        rw [retireCount, count, subNat _ nonempty, countEq]
        omega
      have insideNext : (reg step 3).toNat < (reg step 2).toNat := by
        rw [headEq, stable.capacity]
        exact advanceInside inside
      have lease (i : Nat) (valid : i < (reg step 2).toNat) :
          step.mem.canRead (slotInfoAddress step i) 8 = true := by
        rw [stable.capacity] at valid
        rw [infoPreserved stable, stable.memory]
        exact read i valid
      obtain ⟨es, t, path, donePC, doneFrame, finalHead, finalCount, finalLength, reads, noWrites, matchesPublic, scratch, raw⟩ :=
        ih step countNext rfl (stable.running.trans running) (stable.memory ▸ loaded)
          (by simpa only [stable.capacity] using upper) insideNext lease
      refine ⟨probeTrace base s ++ (retireTrace base ++ es), t,
        fetchedAppend pass (fetchedAppend retirement path), donePC,
        scanFrameTrans stable doneFrame, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        raw.trans (show step.regs.read 31 = s.regs.read 31 from probeReserved base s)⟩
      · rw [finalHead]
        simp only [scan, physical, Bool.false_eq_true, if_false, headEq,
          livePreserved stable, stable.capacity]
      · rw [finalCount]
        simp only [scan, physical, Bool.false_eq_true, if_false, headEq,
          livePreserved stable, stable.capacity]
      · simp only [List.length_append, length, retireTrace, List.length_map,
          List.length_cons, List.length_nil]
        omega
      · rw [List.filterMap_append, List.filterMap_append, addresses, reads]
        simp only [retireTrace, List.map_cons, List.map_nil, List.filterMap_cons_none,
          List.filterMap_nil, List.nil_append, List.cons_append, List.nil_append,
          scan, physical, Bool.false_eq_true, if_false, headEq, livePreserved stable,
          stable.capacity, infoPreserved stable, addressAtHead]
      · rw [List.filterMap_append, List.filterMap_append, writes, noWrites]
        rfl

      · rw [matchesPublic]
        simp only [scanTrace, physical, Bool.false_eq_true, if_false, probeTrace, if_neg nonempty,
          addressAtHead, headEq, stable.capacity, livePreserved stable]
        have sameAddr : slotInfoAddress step = slotInfoAddress s := funext (infoPreserved stable)
        rw [sameAddr]
      · have cleanStep : reg step 5 = 0 := by
          change reg (retire base (probe base s)) 5 = 0
          simp only [retireScratch, probeScratch base s nonempty, if_neg oldest]
        unfold PublicScratch at scratch ⊢
        rw [if_neg nonempty]
        by_cases emptyNext : reg step 4 = 0
        · rw [if_pos emptyNext, cleanStep] at scratch
          exact .inl scratch
        · simpa only [if_neg emptyNext] using scratch

theorem scan_fetched : TraceLoopExpected := by
  intro base s pc running loaded upper inside reads
  obtain ⟨events, after, path, finish, frame, head, count, bound, reads, writes, trace, _⟩ :=
    scan_scratch base s pc running loaded upper inside reads
  exact ⟨events, after, path, finish, frame, head, count, bound, reads, writes, trace⟩

private theorem enteredRegister (s : State) (r : BitVec 5) (h2 : r ≠ 2#5)
    (h3 : r ≠ 3#5) (h4 : r ≠ 4#5) :
    reg (enter s) r = reg s r := by
  by_cases zero : r = 31#5 <;>
    simp [enter, reg, State.readReg64, State.writeReg64, State.setPC,
      RegFile.read, RegFile.write, zero, h2, h3, h4]

private theorem finishedRegister (s : State) (r : BitVec 5) (h0 : r ≠ 0#5) :
    reg (finish s) r = reg s r := by
  by_cases zero : r = 31#5 <;>
    simp [finish, reg, State.readReg64, State.writeReg64, State.setPC, State.setMem,
      RegFile.read, RegFile.write, zero, h0]

set_option maxHeartbeats 2500000 in
theorem trace_platform :
  ∀ (base : Word) (s : State), ExecutionEntry base s →
    ∃ events t, Fetched (program base) events s t ∧
      t.pc = reg s 30 ∧ t.status = .Running ∧ reg t 0 = 0 ∧
      t.mem = referenceMemory s ∧ t.sp = s.sp ∧
      (∀ r : BitVec 5, 6 ≤ r.toNat → reg t r = reg s r) ∧
      t.vregs = s.vregs ∧ t.trace = s.trace ∧
      events.length ≤ 11 * (word s 16).toNat + 13 ∧
      events.filterMap (·.2.1) = readTrace s ∧
      events.filterMap (·.2.2) = [(metadata s + 8, 8), (metadata s + 16, 8)] ∧
      events = publicTrace base s ∧
      platformState t = platformState s ∧ t.regs.read 31 = s.regs.read 31 ∧
      PublicScratch (word s 16) (reg s 5) (reg t 5) := by
  intro base s h
  have entryPath := enter_reads base s h.entry h.running h.image h.metadataReads
  have cap : reg (enter s) 2 = word s 0 := rfl
  have oldHead : reg (enter s) 3 = word s 8 := rfl
  have oldCount : reg (enter s) 4 = word s 16 := rfl
  have metadataSame : metadata (enter s) = metadata s := rfl
  have ring : records (enter s) = records s := rfl
  have memory : (enter s).mem = s.mem := rfl
  have address (i : Nat) : slotInfoAddress (enter s) i = slotInfoAddress s i := by
    simp only [slotInfoAddress, ring]
  have liveMap : slotLive (enter s) = slotLive s := by
    funext i
    simp only [slotLive, address, memory]
  have start : (enter s).pc = atSite base 3 := by
    change s.pc + 12 = _
    rw [h.entry]
    rfl
  have lease (i : Nat) (safe : i < (reg (enter s) 2).toNat) :
      (enter s).mem.canRead (slotInfoAddress (enter s) i) 8 = true := by
    rw [cap] at safe
    rw [memory, address]
    exact h.ringReads i safe
  obtain ⟨es, tail, loop, exitPC, safeFrame, scanHead, scanCount, bound, reads, writes, matchesPublic, scratch, raw⟩ :=
    scan_scratch base (enter s) start h.running h.image
      (by rw [cap]; exact h.boundedCapacity)
      (by rw [cap, oldHead]; exact h.headInRange) lease
  rw [cap, oldHead, oldCount, liveMap] at scanHead scanCount reads
  rw [oldCount] at bound
  obtain ⟨outHead, outCount, _, _, _, _, _⟩ :=
    scan_matches_reference (slotLive s) (word s 0).toNat (word s 8).toNat (word s 16).toNat h.headInRange
  have headEq : reg tail 3 = referenceHead s := by
    simp only [referenceHead, ← outHead, ← scanHead, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have countEq : reg tail 4 = referenceCount s := by
    simp only [referenceCount, ← outCount, ← scanCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have headPtr : metadata tail + 8 = metadata s + 8 :=
    congrArg (· + 8) (safeFrame.metadata.trans metadataSame)
  have countPtr : metadata tail + 16 = metadata s + 16 :=
    congrArg (· + 16) (safeFrame.metadata.trans metadataSame)
  have ram : tail.mem = s.mem := safeFrame.memory.trans memory
  have suffix := store_and_return base tail exitPC (safeFrame.running.trans h.running)
    (ram ▸ h.image) (headPtr ▸ h.headSeparate) (countPtr ▸ h.countSeparate)
    (by rw [ram, headPtr]; exact h.headWrite) (by rw [ram, countPtr]; exact h.countWrite)
  let pre : List TraceEvent := [(base, some (metadata s, 8), none),
    (base + 4, some (metadata s + 8, 8), none), (base + 8, some (metadata s + 16, 8), none)]
  refine ⟨pre ++ (es ++ finishTrace base tail), finish tail,
    fetchedAppend entryPath (fetchedAppend loop suffix), ?_, safeFrame.running.trans h.running,
    rfl, ?_, safeFrame.stack, ?_, safeFrame.vector, safeFrame.syscallTrace, ?_, ?_, ?_, ?_, safeFrame.platform, raw, ?_⟩
  · exact (safeFrame.nonvolatile 30 (by decide)).trans (enteredRegister s 30 (by decide) (by decide) (by decide))
  · change (tail.mem.write64 (metadata tail + 8) (reg tail 3)).write64
        (metadata tail + 16) (reg tail 4) = _
    rw [ram, headPtr, countPtr, headEq, countEq]
    rfl
  · intro r rMin
    have h0 : r ≠ 0#5 := by intro e; simp [e] at rMin
    have h2 : r ≠ 2#5 := by intro e; simp [e] at rMin
    have h3 : r ≠ 3#5 := by intro e; simp [e] at rMin
    have h4 : r ≠ 4#5 := by intro e; simp [e] at rMin
    exact (finishedRegister tail r h0).trans ((safeFrame.nonvolatile r rMin).trans
      (enteredRegister s r h2 h3 h4))
  · simp only [List.length_append, pre, finishTrace, List.length_cons, List.length_nil]
    omega
  · rw [List.filterMap_append, List.filterMap_append, reads]
    simp only [readTrace, pre, finishTrace, List.filterMap_cons_some, List.filterMap_cons_none,
      List.filterMap_nil, List.append_nil, address]
    rfl
  · rw [List.filterMap_append, List.filterMap_append, writes]
    simp only [pre, finishTrace, List.filterMap_cons_some, List.filterMap_cons_none,
      List.filterMap_nil, List.nil_append, headPtr, countPtr]
    rfl

  · have addr : slotInfoAddress (enter s) = slotInfoAddress s := funext address
    have tailTrace : finishTrace base tail = finishTrace base s := by
      simp only [finishTrace, headPtr, countPtr]
    simp only [publicTrace, pre, matchesPublic, addr, liveMap, cap, oldHead, oldCount, tailTrace]

  · rw [finishedRegister tail 5 (by decide)]
    rw [oldCount, enteredRegister s 5 (by decide) (by decide) (by decide)] at scratch
    exact scratch

theorem trace_scratch : TraceScratchExpected := by
  intro base s entry
  obtain ⟨es,t,f,pc,running,status,mem,sp,regs,vec,tr,bound,reads,writes,pub,_,_,scratch⟩ :=
    trace_platform base s entry
  exact ⟨es,t,f,pc,running,status,mem,sp,regs,vec,tr,bound,reads,writes,pub,scratch⟩

theorem trace_execution : TraceExecutionExpected := by
  intro base s entry
  obtain ⟨events, after, path, ip, running, status, mem, sp, abi, vregs, syscalls, bound, reads, writes, trace, _⟩ :=
    trace_scratch base s entry
  exact ⟨events, after, path, ip, running, status, mem, sp, abi, vregs, syscalls, bound, reads, writes, trace⟩

theorem execution : ExecutionExpected := by
  intro base s e
  obtain ⟨events, t, path, ip, running, status, mem, sp, abi, vregs, syscalls, bound, reads, writes, _⟩ :=
    trace_execution base s e
  exact ⟨events, t, path, ip, running, status, mem, sp, abi, vregs, syscalls, bound, reads, writes⟩

private theorem scanTrace_public (base : Word) (addr : Nat → Word)
    (left right : Nat → Bool) (cap head count : Nat) (inside : head < cap)
    (matchesPublic : ∀ i, i < cap → left i = right i) :
    scanTrace base addr left cap head count = scanTrace base addr right cap head count := by
  induction count generalizing head with
  | zero => rfl
  | succ n ih =>
    simp only [scanTrace, matchesPublic head inside]
    split
    · rfl
    · rw [ih _ (advanceInside inside)]

theorem trace_noninterference : TraceNoninterferenceExpected := by
  intro base s t leftEntry rightEntry matchesPublic
  obtain ⟨metadataEq, ring, target, words, live⟩ := matchesPublic
  have c0 := words 0 (by decide)
  have c8 := words 8 (by decide)
  have c16 := words 16 (by decide)
  have addr : slotInfoAddress s = slotInfoAddress t := by
    funext i
    simp only [slotInfoAddress, ring]
  have scan := scanTrace_public base (slotInfoAddress s) (slotLive s) (slotLive t) (word s 0).toNat
    (word s 8).toNat (word s 16).toNat leftEntry.headInRange live
  have same : publicTrace base s = publicTrace base t := by
    simp only [publicTrace, finishTrace, metadataEq, ← c0, ← c8, ← c16, ← addr, scan]
  obtain ⟨es, left, lpath, lip, _, _, _, _, _, _, _, _, _, _, lpub⟩ := trace_execution base s leftEntry
  obtain ⟨fs, right, rpath, rip, _, _, _, _, _, _, _, _, _, _, rpub⟩ := trace_execution base t rightEntry
  exact ⟨es, left, right, lpath, (lpub.trans (same.trans rpub.symm)).symm ▸ rpath,
    lip, rip, lip.trans (target.trans rip.symm)⟩

private theorem linkedExecution (p : Quic.Put24.Contract.Profile) : LinkedExecutionExpected p := by
  intro load site s linked entry _
  exact ⟨Linked.loaded_target p load site s.mem.read8 linked, execution load.actualEntry s entry⟩

theorem linux_execution : LinkedExecutionExpected .linuxArm := linkedExecution .linuxArm
theorem macos_execution : LinkedExecutionExpected .macosArm := linkedExecution .macosArm
theorem windows_execution : LinkedExecutionExpected .windowsArm := linkedExecution .windowsArm

end Quic.RingTidy.ARM64

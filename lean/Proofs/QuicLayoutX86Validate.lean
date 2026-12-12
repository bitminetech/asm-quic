import Proofs.QuicLayoutX86Core

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem nextOffset (base : Address) (s : Cpu) (off len : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off) :
    s.rip + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc]

/-- With both physical extents available, the core begins reading the config at offset 27. -/
theorem enterValidation {os : OS} {load : Load os.profile} {s : Cpu}
    (h : Entry os load s) (outputRoom : resultSize ≤ (key os load s).outputExtent)
    (inputRoom : configPrefix ≤ (key os load s).configExtent) :
    ∃ trace t, BeforeReturn load.actualEntry s trace t ∧ trace.length = 5 ∧
      t.rip = load.actualEntry + 27 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = s.regs.set .rsi s.regs.rdx ∧ ambient t = ambient s := by
  let base := load.actualEntry
  let outSize := s.mem.readSize .q (s.regs.rsi + 8)
  let inSize := s.mem.readSize .q s.regs.rsi
  have outBound : ¬ outSize.toNat < (32 : Address).toNat := by
    simp only [key, publicView, resultSize, readWord_at] at outputRoom
    exact Nat.not_lt.mpr outputRoom
  have inBound : ¬ inSize.toNat < (192 : Address).toNat := by
    simp only [key, publicView, configPrefix, readWord_at] at inputRoom
    have zero : s.regs.rsi + (BitVec.ofNat 64 0) = s.regs.rsi := BitVec.add_zero _
    rw [zero] at inputRoom
    exact Nat.not_lt.mpr inputRoom
  let a := (s.setFlags (Flags.sub .q outSize 32 s.flags)).setRip (base + 5)
  let b := a.setRip (base + 11)
  let c := (b.setFlags (Flags.sub .q inSize 192 b.flags)).setRip (base + 18)
  let d := c.setRip (base + 24)
  let t := (d.setReg .q .rsi s.regs.rdx).setRip (base + 27)
  let cmpOut : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 32), 5⟩
  let cmpIn : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 192), 7⟩
  let move : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdx),3⟩
  have start : s.rip = base + BitVec.ofNat 64 0 := by
    rw [show base + BitVec.ofNat 64 0 = base from BitVec.add_zero _]
    exact h.pc
  have first : step cmpOut s = a := by
    rw [show cmpOut = _ from rfl, memCmp s .rsi 8 (.imm 32) 5 h.running (by decide),
      readImmQ, h.pc]
    rfl
  have second : step cmpIn b = c := by
    rw [show cmpIn = _ from rfl, memCmp b .rsi 0 (.imm 192) 7 h.running (by decide), readImmQ]
    have zero : s.regs.rsi + (0 : Address) = s.regs.rsi := BitVec.add_zero _
    simp [c, b, a, inSize, Cpu.setRip, Cpu.setFlags, Regs.get, zero, BitVec.add_assoc]
  have endOut : Cc.eval .b a.flags = false := by
    rw [show a.flags = Flags.sub .q outSize 32 s.flags from rfl, cmpBelow]
    exact decide_eq_false outBound
  have endIn : Cc.eval .b c.flags = false := by
    rw [show c.flags = Flags.sub .q inSize 192 b.flags from rfl, cmpBelow]
    exact decide_eq_false inBound
  have path1 := branchPair 0 11 356 cmpOut .b 345 6 h.code start h.running
    (show a.ms = none from h.running) (show a.mem = s.mem from rfl) (show a.rip = _ from rfl)
    first (by decide) (by decide) (h.canonicalCode 356 (by decide)) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
  rw [endOut] at path1
  have pair1 : BeforeReturn base s _ b := path1
  have path2 := branchPair 11 24 362 cmpIn .b 338 6 (show memoryImage base b.mem = _ from h.code)
    (show b.rip = _ from rfl) (show b.ms = none from h.running) (show c.ms = none from h.running)
    (show c.mem = b.mem from rfl) (show c.rip = _ from rfl) second
    (by decide) (by decide) (h.canonicalCode 362 (by decide)) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
  rw [endIn] at path2
  have pair2 : BeforeReturn base b _ d := path2
  have path3 : BeforeReturn base d [observe d move] t :=
    BeforeReturn.atOffset 24 h.code h.running rfl (by decide) (by decide +kernel) (by decide)
      (by rw [show move = _ from rfl, regMove d .rsi .rdx 3 h.running]; simp [t, d, c, b, a, Cpu.setRip, Cpu.setFlags, Regs.get, BitVec.add_assoc])
  refine ⟨_, t, pair1.join (pair2.join path3), rfl, rfl, rfl, h.running, ?_, ?_⟩
  · simp [t, d, c, b, a, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView]
  · simp [t, d, c, b, a, Cpu.setReg, Cpu.setRip, Cpu.setFlags, ambient, Flags.sub,
      Flags.fromResult]

/-- Return invalid-config status after any rejecting validation guard. -/
theorem rejectConfig {base : Address} {s : Cpu}
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + 362)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    ∃ trace t, Fetched base s trace t ∧ trace.length = 2 ∧ t.mem = s.mem ∧
      t.regs = {s.regs with rax := 6, rsp := s.regs.rsp + 8} ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ ambient t = ambient s := by
  let status : Instr := ⟨.mov .d (.reg .rax) (.imm 6),5⟩
  let q := (s.setReg .d .rax 6).setRip (base + 367)
  have statusPath : BeforeReturn base s [observe s status] q := by
    apply BeforeReturn.atOffset 362 code live pc (by decide) (by decide +kernel) (by decide)
    rw [show status = _ from rfl, regImmediate _ _ _ _ _ live]
    simp [q, pc, Value.trunc, Size.mask, BitVec.add_assoc]
  have suffix : Fetched base q [observe q ⟨.ret,1⟩]
      ((q.setReg .q .rsp (q.regs.rsp + 8)).setRip (q.mem.readSize .q q.regs.rsp)) :=
    returnAt 367 code live rfl (by decide) (by decide +kernel) canonicalReturn
  refine ⟨_, _, statusPath.thenReturn suffix, rfl, rfl, ?_, rfl, live, rfl⟩
  simp [q, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView, Value.trunc, Size.mask]

private theorem ambient_flags (s : Cpu) (f : Flags) (addr : Address)
    (df : f.df = s.flags.df) : ambient ((s.setFlags f).setRip addr) = ambient s := by
  simp [ambient, Cpu.setFlags, Cpu.setRip, df]

theorem cmpGuard {base : Address} {s : Cpu} (off after target : Nat)
    (left right : Operand) (cmpLen : Nat) (cc : Cc) (disp : Address) (len : Nat)
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 off) (a b : Address)
    (effect : step ⟨.bin .cmp .q left right, cmpLen⟩ s =
      (s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 cmpLen))
    (fall : off + cmpLen + len = after)
    (jump : BitVec.ofNat 64 after + disp = BitVec.ofNat 64 target)
    (canonicalTarget : canonical (base + BitVec.ofNat 64 target) = true)
    (inBounds : off < 2^64 ∧ off + cmpLen < 2^64)
    (decCmp : decode (x86Image.drop off) = some ⟨.bin .cmp .q left right,cmpLen⟩)
    (decBranch : decode (x86Image.drop (off + cmpLen)) = some ⟨.jcc cc disp,len⟩) :
    ∃ trace t, BeforeReturn base s trace t ∧ trace.length = 2 ∧
      t.rip = base + BitVec.ofNat 64
        (if cc.eval (Flags.sub .q a b s.flags) then target else after) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ ambient t = ambient s := by
  let mid := (s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 cmpLen)
  have jumpPair := branchPair off after target ⟨.bin .cmp .q left right,cmpLen⟩ cc disp len
    code pc live (show mid.ms = none from live) (show mid.mem = s.mem from rfl)
    (show mid.rip = _ from nextOffset base s off cmpLen pc) effect fall jump canonicalTarget
    inBounds decCmp decBranch (by intro h; cases h)
  refine ⟨_, _, jumpPair, rfl, rfl, rfl, rfl, live, ?_⟩
  exact ambient_flags s _ _ (by simp [Flags.sub, Flags.fromResult])

theorem testGuard {base : Address} {s : Cpu} (off after target : Nat)
    (left right : GPR) (cmpLen : Nat) (cc : Cc) (disp : Address) (len : Nat)
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (fall : off + cmpLen + len = after)
    (jump : BitVec.ofNat 64 after + disp = BitVec.ofNat 64 target)
    (canonicalTarget : canonical (base + BitVec.ofNat 64 target) = true)
    (inBounds : off < 2^64 ∧ off + cmpLen < 2^64)
    (decCmp : decode (x86Image.drop off) = some ⟨.bin .test .q (.reg left) (.reg right),cmpLen⟩)
    (decBranch : decode (x86Image.drop (off + cmpLen)) = some ⟨.jcc cc disp,len⟩) :
    ∃ trace t, BeforeReturn base s trace t ∧ trace.length = 2 ∧
      t.rip = base + BitVec.ofNat 64 (if cc.eval (Flags.logic .q
        (s.regs.get left &&& s.regs.get right) s.undefBit.1 s.flags) then target else after) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ ambient t = ambient s := by
  let mid := ((s.undefBit.2).setFlags
    (Flags.logic .q (s.regs.get left &&& s.regs.get right) s.undefBit.1 s.flags)).setRip
      (s.rip + BitVec.ofNat 64 cmpLen)
  have jumpPair := branchPair off after target ⟨.bin .test .q (.reg left) (.reg right),cmpLen⟩ cc disp len
    code pc live (show mid.ms = none from live) (show mid.mem = s.mem from rfl)
    (show mid.rip = _ from nextOffset base s off cmpLen pc) (testRegs s left right cmpLen live)
    fall jump canonicalTarget inBounds decCmp decBranch (by intro h; cases h)
  refine ⟨_, _, jumpPair, rfl, rfl, rfl, rfl, live, ?_⟩
  simp [mid, ambient, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Flags.logic, Flags.fromResult]

private theorem loadConfig {base : Address} {s : Cpu} (off len : Nat)
    (dst : GPR) (field : Address) (code : memoryImage base s.mem = x86Image)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off < 2^64)
    (decoded : decode (x86Image.drop off) =
      some ⟨.mov .q (.reg dst) (.mem {base := some .rdi, disp := field}),len⟩) :
    ∃ trace t, BeforeReturn base s trace t ∧ trace.length = 1 ∧
      t.rip = base + BitVec.ofNat 64 (off + len) ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = s.regs.set dst (s.mem.readSize .q (s.regs.rdi + field)) ∧ ambient t = ambient s := by
  let instruction : Instr := ⟨.mov .q (.reg dst) (.mem {base := some .rdi, disp := field}),len⟩
  let t := (s.setReg .q dst (s.mem.readSize .q (s.regs.rdi + field))).setRip
    (s.rip + BitVec.ofNat 64 len)
  have stepTaken : step instruction s = t := regLoad s dst .rdi field len live
  refine ⟨[observe s instruction], t, BeforeReturn.atOffset off code live pc fits decoded
    (by intro h; cases h) stepTaken, rfl, nextOffset base s off len pc, rfl, live, ?_, rfl⟩
  simp [t, Cpu.setRip, Cpu.setReg, Value.writeView]

private theorem setBound {base : Address} {s : Cpu} (off : Nat)
    (value : Address) (code : memoryImage base s.mem = x86Image)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 off) (fits : off < 2^64)
    (decoded : decode (x86Image.drop off) = some ⟨.mov .q (.reg .r11) (.imm value),10⟩) :
    ∃ trace t, BeforeReturn base s trace t ∧ trace.length = 1 ∧
      t.rip = base + BitVec.ofNat 64 (off + 10) ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = s.regs.set .r11 value ∧ ambient t = ambient s := by
  let instruction : Instr := ⟨.mov .q (.reg .r11) (.imm value),10⟩
  let t := (s.setReg .q .r11 value).setRip (s.rip + BitVec.ofNat 64 10)
  have stepTaken : step instruction s = t := by
    rw [show instruction = _ from rfl, regImmediate _ _ _ _ _ live]
    simp [t, Value.trunc, Size.mask, show value &&& 18446744073709551615#64 = value from BitVec.and_allOnes]
  refine ⟨[observe s instruction], t, BeforeReturn.atOffset off code live pc fits decoded
    (by intro h; cases h) stepTaken, rfl, nextOffset base s off 10 pc, rfl, live, ?_, rfl⟩
  simp [t, Cpu.setRip, Cpu.setReg, Value.writeView]

private theorem prepareHeapMask {base : Address} {s : Cpu}
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none) (pc : s.rip = base + 159) :
    ∃ trace t, BeforeReturn base s trace t ∧ trace.length = 1 ∧
      t.rip = base + 163 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = s.regs.set .rax (s.regs.r10 - 1) ∧ ambient t = ambient s := by
  let instruction : Instr := ⟨.lea .q .rax {base := some .r10, disp := -1},4⟩
  let t := (s.setReg .q .rax (s.regs.r10 - 1)).setRip (base + 163)
  have stepTaken : step instruction s = t := by
    simp [t, instruction, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg,
      Cpu.setRip, Ea.addr, Ea.offset, Regs.get, pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  refine ⟨[observe s instruction], t, BeforeReturn.atOffset 159 code live pc
    (by decide) (by decide +kernel) (by decide) stepTaken, rfl, rfl, rfl, live, ?_, rfl⟩
  simp [t, Cpu.setRip, Cpu.setReg, Value.writeView]

private theorem configRoom {base : Address} {s : Cpu}
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none) (pc : s.rip = base + 27)
    (target : canonical (base + 362) = true) :
    let size := s.mem.readSize .q s.regs.rdi
    ∃ trace t, BeforeReturn base s trace t ∧ trace.length = 2 ∧
      t.rip = base + BitVec.ofNat 64 (if size.toNat < 192 then 362 else 40) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧ ambient t = ambient s := by
  intro size
  have effect : step ⟨.bin .cmp .q (.mem {base := some .rdi}) (.imm 192),7⟩ s =
      (s.setFlags (Flags.sub .q size 192 s.flags)).setRip (s.rip + 7) := by
    rw [memCmp s .rdi 0 (.imm 192) 7 live (by decide), readImmQ]
    have zero : s.regs.rdi + (0 : Address) = s.regs.rdi := BitVec.add_zero _
    simp [Regs.get, size, zero]
  obtain ⟨trace, t, path, len, pos, regs, mem, running, state⟩ :=
    cmpGuard 27 40 362 (.mem {base := some .rdi}) (.imm 192) 7 .b 322 6
      code live pc size 192 effect (by decide) (by decide) target (by decide)
      (by decide +kernel) (by decide +kernel)
  refine ⟨trace, t, path, len, ?_, regs, mem, running, state⟩
  simpa only [cmpBelow, decide_eq_true_eq] using pos

private structure Checked (base : Address) (s : Cpu) (passed : Prop)
    (out : Nat) (limit : Nat) (expected : Regs) where
  trace : List Observation
  state : Cpu
  fetched : BeforeReturn base s trace state
  bounded : trace.length ≤ limit
  pcPass : passed → state.rip = base + BitVec.ofNat 64 out
  pcFail : ¬passed → state.rip = base + 362
  memory : state.mem = s.mem
  running : state.ms = none
  registers : passed → state.regs = expected
  saved : nonvolatile state = nonvolatile s
  stack : state.regs.rsp = s.regs.rsp
  ambientState : ambient state = ambient s

private theorem checkedCompare {base : Address} {s : Cpu} (off out : Nat)
    (left right : Operand) (cmpLen : Nat) (cc : Cc) (disp : Address) (len : Nat)
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 off) (a b : Address)
    (effect : step ⟨.bin .cmp .q left right, cmpLen⟩ s =
      (s.setFlags (Flags.sub .q a b s.flags)).setRip (s.rip + BitVec.ofNat 64 cmpLen))
    (fall : off + cmpLen + len = out)
    (jump : BitVec.ofNat 64 out + disp = 362)
    (target : canonical (base + 362) = true)
    (inBounds : off < 2^64 ∧ off + cmpLen < 2^64)
    (decCmp : decode (x86Image.drop off) = some ⟨.bin .cmp .q left right,cmpLen⟩)
    (decBranch : decode (x86Image.drop (off + cmpLen)) = some ⟨.jcc cc disp,len⟩)
    (passed : Prop) (correct : Cc.eval cc (Flags.sub .q a b s.flags) = false ↔ passed) :
    Nonempty (Checked base s passed out 2 s.regs) := by
  obtain ⟨tr, t, path, length, position, regs, memory, running, state⟩ :=
    cmpGuard off out 362 left right cmpLen cc disp len
      code live pc a b effect fall jump target inBounds decCmp decBranch
  refine ⟨⟨tr, t, path, by omega, ?_, ?_, memory, running, fun _ => regs, ?_, ?_, state⟩⟩
  · intro yes
    rw [position, correct.mpr yes]
    rfl
  · intro no
    have yes : Cc.eval cc (Flags.sub .q a b s.flags) = true := by
      cases h : Cc.eval cc (Flags.sub .q a b s.flags)
      · exact (no (correct.mp h)).elim
      · rfl
    rw [position, yes]
    rfl
  · simp [nonvolatile, regs]
  · rw [regs]

private theorem checkedTest {base : Address} {s : Cpu} (off out : Nat)
    (left right : GPR) (cmpLen : Nat) (cc : Cc) (disp : Address) (len : Nat)
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (fall : off + cmpLen + len = out) (jump : BitVec.ofNat 64 out + disp = 362)
    (target : canonical (base + 362) = true) (inBounds : off < 2^64 ∧ off + cmpLen < 2^64)
    (decCmp : decode (x86Image.drop off) = some ⟨.bin .test .q (.reg left) (.reg right),cmpLen⟩)
    (decBranch : decode (x86Image.drop (off + cmpLen)) = some ⟨.jcc cc disp,len⟩)
    (passed : Prop) (correct : Cc.eval cc (Flags.logic .q
        (s.regs.get left &&& s.regs.get right) s.undefBit.1 s.flags) = false ↔ passed) :
    Nonempty (Checked base s passed out 2 s.regs) := by
  obtain ⟨tr, t, path, length, position, regs, memory, running, state⟩ :=
    testGuard off out 362 left right cmpLen cc disp len
      code live pc fall jump target inBounds decCmp decBranch
  refine ⟨⟨tr, t, path, by omega, ?_, ?_, memory, running, fun _ => regs, ?_, ?_, state⟩⟩
  · intro yes
    rw [position, correct.mpr yes]
    rfl
  · intro no
    have fails : Cc.eval cc (Flags.logic .q (s.regs.get left &&& s.regs.get right)
        s.undefBit.1 s.flags) ≠ false := fun e => no (correct.mp e)
    have yes : Cc.eval cc (Flags.logic .q (s.regs.get left &&& s.regs.get right)
        s.undefBit.1 s.flags) = true := by
      cases h : Cc.eval cc (Flags.logic .q (s.regs.get left &&& s.regs.get right) s.undefBit.1 s.flags)
      · exact (fails h).elim
      · rfl
    rw [position, yes]
    rfl
  · simp [nonvolatile, regs]
  · rw [regs]

private theorem Checked.next {base : Address} {s : Cpu} {first second : Prop}
    {middle out fuel extra : Nat} {regs result : Regs}
    (before : Checked base s first middle fuel regs)
    (remaining : first → Nonempty (Checked base before.state second out extra result)) :
    Nonempty (Checked base s (first ∧ second) out (fuel + extra) result) := by
  by_cases yes : first
  · obtain ⟨after⟩ := remaining yes
    refine ⟨⟨before.trace ++ after.trace, after.state, before.fetched.join after.fetched,
      ?_, fun h => after.pcPass h.2, fun h => after.pcFail (fun h' => h ⟨yes, h'⟩),
      after.memory.trans before.memory, after.running, fun h => after.registers h.2,
      after.saved.trans before.saved, after.stack.trans before.stack,
      after.ambientState.trans before.ambientState⟩⟩
    rw [List.length_append]
    exact Nat.add_le_add before.bounded after.bounded
  · exact ⟨⟨before.trace, before.state, before.fetched, by have := before.bounded; omega,
      fun h => (yes h.1).elim, fun _ => before.pcFail yes, before.memory, before.running,
      fun h => (yes h.1).elim, before.saved, before.stack, before.ambientState⟩⟩

private def Checked.cast {base : Address} {s : Cpu} {p q : Prop}
    {off limit : Nat} {regs other : Regs} (r : Checked base s p off limit regs)
    (condition : p ↔ q) (written : regs = other) :
    Checked base s q off limit other :=
  ⟨r.trace, r.state, r.fetched, r.bounded, fun h => r.pcPass (condition.mpr h),
    fun h => r.pcFail (fun h' => h (condition.mp h')), r.memory, r.running,
    fun h => (r.registers (condition.mpr h)).trans written, r.saved, r.stack, r.ambientState⟩

private theorem Checked.load {base : Address} {s : Cpu} {passed : Prop} {off fuel : Nat} {regs : Regs}
    (r : Checked base s passed off fuel regs) (code : memoryImage base s.mem = x86Image)
    (dst : GPR) (len : Nat) (field : Address) (allowed : dst = .rax ∨ dst = .r8 ∨ dst = .r9 ∨ dst = .r10)
    (fits : off < 2^64)
    (decoded : decode (x86Image.drop off) =
      some ⟨.mov .q (.reg dst) (.mem {base := some .rdi, disp := field}),len⟩) :
    Nonempty (Checked base s passed (off+len) (fuel+1)
      (regs.set dst (s.mem.readSize .q (regs.rdi + field)))) := by
  have result := r.next (second := True) (out := off + len) (extra := 1)
    (result := regs.set dst (s.mem.readSize .q (regs.rdi + field))) (fun yes => by
      have current := r.registers yes
      obtain ⟨trace, t, path, bound, pc, memory, live, reg, state⟩ :=
        loadConfig off len dst field (r.memory ▸ code) r.running (r.pcPass yes) fits decoded
      have updated : t.regs = regs.set dst (s.mem.readSize .q (regs.rdi + field)) := by
        rw [reg, current, r.memory]
      refine ⟨⟨trace, t, path, by omega, fun _ => pc, fun no => (no trivial).elim,
        memory, live, fun _ => updated, ?_, ?_, state⟩⟩
      · rcases allowed with h | h | h | h <;> subst dst <;> simp [nonvolatile, reg, Regs.set]
      · rcases allowed with h | h | h | h <;> subst dst <;> simp [reg, Regs.set])
  obtain ⟨success⟩ := result
  exact ⟨success.cast (by simp) rfl⟩

private theorem Checked.bound {base : Address} {s : Cpu} {passed : Prop} {off fuel : Nat} {regs : Regs}
    (r : Checked base s passed off fuel regs) (code : memoryImage base s.mem = x86Image)
    (value : Address) (fits : off < 2^64)
    (decoded : decode (x86Image.drop off) = some ⟨.mov .q (.reg .r11) (.imm value),10⟩) :
    Nonempty (Checked base s passed (off+10) (fuel+1) (regs.set .r11 value)) := by
  obtain ⟨closed⟩ := r.next (second := True) (out := off + 10) (extra := 1)
    (result := regs.set .r11 value) (fun yes => by
      have current := r.registers yes
      obtain ⟨trace, t, path, len, pc, memory, live, reg, state⟩ :=
        setBound off value (r.memory ▸ code) r.running (r.pcPass yes) fits decoded
      refine ⟨⟨trace, t, path, by omega, fun _ => pc, fun no => (no trivial).elim,
        memory, live, fun _ => by rw [reg, current], ?_, ?_, state⟩⟩
      · simp [nonvolatile, reg, Regs.set]
      · simp [reg, Regs.set])
  exact ⟨closed.cast (by simp) rfl⟩

private theorem Checked.heapMask {base : Address} {s : Cpu} {passed : Prop} {fuel : Nat}
    {regs : Regs} (r : Checked base s passed 159 fuel regs)
    (code : memoryImage base s.mem = x86Image) :
    Nonempty (Checked base s passed 163 (fuel+1) (regs.set .rax (regs.r10 - 1))) := by
  obtain ⟨closed⟩ := r.next (second := True) (out := 163) (extra := 1)
    (result := regs.set .rax (regs.r10 - 1)) (fun yes => by
      have current := r.registers yes
      obtain ⟨trace, t, path, len, pc, memory, live, reg, state⟩ :=
        prepareHeapMask (r.memory ▸ code) r.running (r.pcPass yes)
      refine ⟨⟨trace, t, path, by omega, fun _ => pc, fun no => (no trivial).elim,
        memory, live, fun _ => by rw [reg, current], ?_, ?_, state⟩⟩
      · simp [nonvolatile, reg, Regs.set]
      · simp [reg, Regs.set])
  exact ⟨closed.cast (by simp) rfl⟩

private theorem Checked.compare {base : Address} {s : Cpu} {passed : Prop} {off fuel : Nat}
    {regs : Regs} (r : Checked base s passed off fuel regs)
    (code : memoryImage base s.mem = x86Image) (target : canonical (base + 362) = true)
    (out : Nat) (left right : Operand) (cmpLen : Nat) (cc : Cc) (disp : Address) (len : Nat)
    (a b : Address) (passes : Prop)
    (effect : ∀ q : Cpu, q.ms = none → q.regs = regs → q.mem = s.mem →
      step ⟨.bin .cmp .q left right, cmpLen⟩ q =
        (q.setFlags (Flags.sub .q a b q.flags)).setRip (q.rip + BitVec.ofNat 64 cmpLen))
    (correct : ∀ f, Cc.eval cc (Flags.sub .q a b f) = false ↔ passes)
    (fall : off + cmpLen + len = out) (jump : BitVec.ofNat 64 out + disp = 362)
    (inBounds : off < 2^64 ∧ off + cmpLen < 2^64)
    (decCmp : decode (x86Image.drop off) = some ⟨.bin .cmp .q left right,cmpLen⟩)
    (decBranch : decode (x86Image.drop (off + cmpLen)) = some ⟨.jcc cc disp,len⟩) :
    Nonempty (Checked base s (passed ∧ passes) out (fuel + 2) regs) := by
  apply r.next
  intro yes
  have registers := r.registers yes
  obtain ⟨next⟩ := checkedCompare off out left right cmpLen cc disp len
    (r.memory ▸ code) r.running (r.pcPass yes) a b (effect _ r.running registers r.memory)
    fall jump target inBounds decCmp decBranch passes (correct _)
  exact ⟨next.cast Iff.rfl registers⟩

private theorem Checked.test {base : Address} {s : Cpu} {passed : Prop} {off fuel : Nat}
    {regs : Regs} (r : Checked base s passed off fuel regs)
    (code : memoryImage base s.mem = x86Image) (target : canonical (base + 362) = true)
    (out : Nat) (left right : GPR) (cmpLen : Nat) (cc : Cc) (disp : Address) (len : Nat)
    (passes : Prop)
    (correct : ∀ u f, Cc.eval cc (Flags.logic .q (regs.get left &&& regs.get right) u f) = false ↔ passes)
    (fall : off + cmpLen + len = out) (jump : BitVec.ofNat 64 out + disp = 362)
    (inBounds : off < 2^64 ∧ off + cmpLen < 2^64)
    (decCmp : decode (x86Image.drop off) = some ⟨.bin .test .q (.reg left) (.reg right),cmpLen⟩)
    (decBranch : decode (x86Image.drop (off + cmpLen)) = some ⟨.jcc cc disp,len⟩) :
    Nonempty (Checked base s (passed ∧ passes) out (fuel + 2) regs) := by
  apply r.next
  intro yes
  have registers := r.registers yes
  obtain ⟨next⟩ := checkedTest off out left right cmpLen cc disp len
    (r.memory ▸ code) r.running (r.pcPass yes) fall jump target inBounds decCmp decBranch passes
    (by rw [registers]; apply correct)
  exact ⟨next.cast Iff.rfl registers⟩

private theorem configLength {base : Address} {s : Cpu}
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none) (pc : s.rip = base + 27)
    (target : canonical (base + 362) = true) :
    Nonempty (Checked base s (192 ≤ (s.mem.readSize .q s.regs.rdi).toNat) 40 2 s.regs) := by
  obtain ⟨trace, t, path, len, pos, regs, mem, running, state⟩ := configRoom code live pc target
  refine ⟨⟨trace, t, path, by omega, ?_, ?_, mem, running, fun _ => regs, ?_, ?_, state⟩⟩
  · intro yes
    rw [pos, if_neg (Nat.not_lt.mpr yes)]
  · intro no
    rw [pos, if_pos (Nat.lt_of_not_ge no)]
    rfl
  · simp [nonvolatile, regs]
  · rw [regs]

private theorem keyTypeGuard {base : Address} {s : Cpu}
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + 55) (accept : canonical (base + 71) = true)
    (reject : canonical (base + 362) = true) :
    Nonempty (Checked base s (s.regs.rax = 1 ∨ s.regs.rax = 2) 71 4 s.regs) := by
  have effect : ∀ value length,
      step ⟨.bin .cmp .q (.reg .rax) (.imm value), length⟩ s =
        (s.setFlags (Flags.sub .q s.regs.rax value s.flags)).setRip
          (s.rip + BitVec.ofNat 64 length) := by
    intro value length
    rw [regCmp s .rax (.imm value) length live (by rfl), readImmQ]
    rfl
  obtain ⟨trace, t, path, len, pos, regs, mem, running, ambientState⟩ :=
    cmpGuard 55 61 71 (.reg .rax) (.imm 1) 4 .e 10 2 code live pc
      s.regs.rax 1 (effect 1 4) (by decide) (by decide) accept (by decide)
      (by decide +kernel) (by decide +kernel)
  have position : t.rip = base + BitVec.ofNat 64 (if s.regs.rax = 1 then 71 else 61) := by
    simpa only [cmpEqual, decide_eq_true_eq] using pos
  by_cases one : s.regs.rax = 1
  · rw [if_pos one] at position
    exact ⟨⟨trace, t, path, by omega, fun _ => position,
      fun notOne => (notOne (Or.inl one)).elim, mem, running, fun _ => regs,
      by simp [nonvolatile, regs], by rw [regs], ambientState⟩⟩
  · rw [if_neg one] at position
    have effectTwo : step ⟨.bin .cmp .q (.reg .rax) (.imm 2),4⟩ t =
        (t.setFlags (Flags.sub .q s.regs.rax 2 t.flags)).setRip (t.rip + 4) := by
      rw [regCmp t .rax (.imm 2) 4 running (by decide), readImmQ, regs]
      rfl
    obtain ⟨tail⟩ := checkedCompare 61 71 (.reg .rax) (.imm 2) 4 .ne 291 6
      (mem ▸ code) running position s.regs.rax 2 effectTwo (by decide) (by decide) reject
      (by decide) (by decide +kernel) (by decide +kernel) (s.regs.rax = 2)
      (by simp [cmpNotEqual])
    refine ⟨⟨trace ++ tail.trace, tail.state, path.join tail.fetched, ?_, ?_, ?_,
      tail.memory.trans mem, tail.running, ?_,
      tail.saved.trans (by simp [nonvolatile, regs]), tail.stack.trans (by rw [regs]),
      tail.ambientState.trans ambientState⟩⟩
    · rw [List.length_append]
      have := tail.bounded
      omega
    · exact fun h => tail.pcPass (h.resolve_left one)
    · exact fun h => tail.pcFail (fun h' => h (Or.inr h'))
    · exact fun h => (tail.registers (h.resolve_left one)).trans regs

private theorem Checked.keyType {base : Address} {s : Cpu} {passed : Prop} {fuel : Nat} {regs : Regs}
    (r : Checked base s passed 55 fuel regs) (code : memoryImage base s.mem = x86Image)
    (accept : canonical (base + 71) = true) (reject : canonical (base + 362) = true) :
    Nonempty (Checked base s (passed ∧ (regs.rax = 1 ∨ regs.rax = 2)) 71 (fuel + 4) regs) := by
  apply r.next
  intro yes
  have registers := r.registers yes
  obtain ⟨keyCheck⟩ := keyTypeGuard (r.memory ▸ code) r.running (r.pcPass yes) accept reject
  exact ⟨keyCheck.cast (by rw [registers]) registers⟩

/-- Run the linked configuration checks, reaching arithmetic precisely for a valid configuration. -/
theorem validateConfig {base : Address} {s : Cpu}
    (code : memoryImage base s.mem = x86Image) (live : s.ms = none) (pc : s.rip = base + 27)
    (keyTarget : canonical (base + 71) = true) (reject : canonical (base + 362) = true) :
    let c := config (byteAt s s.regs.rdi)
    ∃ trace t, BeforeReturn base s trace t ∧ trace.length ≤ 55 ∧
      (valid c → t.rip = base + 300) ∧ (¬ valid c → t.rip = base + 362) ∧
      t.mem = s.mem ∧ t.ms = none ∧ nonvolatile t = nonvolatile s ∧
      t.regs.rsp = s.regs.rsp ∧ ambient t = ambient s ∧
      (valid c → t.regs.rsi = s.regs.rsi ∧ t.regs.r8.toNat = c.connections ∧
        t.regs.r9.toNat = c.streams ∧ t.regs.r10.toNat = c.heapBytes) := by
  intro c
  let word (off : Nat) := s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off)
  have zero : s.regs.rdi + BitVec.ofNat 64 0 = s.regs.rdi := BitVec.add_zero _
  have wordAt (off : Nat) : readWord (byteAt s s.regs.rdi) off = (word off).toNat :=
    readWord_at s s.regs.rdi off
  have asNat (x : Address) (n : Nat) (small : n < 2^64) :
      x = BitVec.ofNat 64 n ↔ x.toNat = n := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have zeroWord (x : Address) : x = 0 ↔ x.toNat = 0 := asNat x 0 (by decide)
  obtain ⟨sizeCheck⟩ := configLength code live pc reject
  obtain ⟨versionCheck⟩ := sizeCheck.compare code reject 51 (.mem {base := some .rdi, disp := 8}) (.imm 1)
    5 .ne 311 6 (word 8) 1 (word 8 = 1)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 8 (.imm 1) 5 running (by decide), readImmQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpNotEqual, decide_eq_false_iff_not]
      exact Classical.not_not)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨keyLoaded⟩ := versionCheck.load code .rax 4 16 (by simp)
    (by decide) (by decide +kernel)
  obtain ⟨keyCheck⟩ := keyLoaded.keyType code keyTarget reject
  obtain ⟨connectionsLoaded⟩ := keyCheck.load code .r8 4 56 (by simp)
    (by decide) (by decide +kernel)
  obtain ⟨connectionsPositive⟩ := connectionsLoaded.test code reject 84 .r8 .r8 3 .e 278 6
    (0 < (word 56).toNat) (by
      intro undef flags
      simp only [testEqual, decide_eq_false_iff_not, Regs.get, Regs.set]
      rw [BitVec.and_self, zeroWord]; change ¬ (word 56).toNat = 0 ↔ _; omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨connectionsBounded⟩ := connectionsPositive.compare code reject 97 (.reg .r8) (.imm 65536)
    7 .ae 265 6 (word 56) 65536 ((word 56).toNat < 65536)
    (by
      intro q running regs mem
      rw [regCmp q .r8 (.imm 65536) 7 running (by decide), readImmQ, regs]
      rfl)
    (by
      intro flags
      simp only [cmpNotBelow, decide_eq_false_iff_not]
      change ¬(65536 ≤ (word 56).toNat) ↔ ((word 56).toNat < 65536); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨streamsLoaded⟩ := connectionsBounded.load code .r9 4 64 (by simp)
    (by decide) (by decide +kernel)
  obtain ⟨streamsPositive⟩ := streamsLoaded.test code reject 110 .r9 .r9 3 .e 252 6
    (0 < (word 64).toNat) (by
      intro undef flags
      simp only [testEqual, decide_eq_false_iff_not, Regs.get, Regs.set]
      rw [BitVec.and_self, zeroWord]; change ¬ (word 64).toNat = 0 ↔ _; omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨streamsBounded⟩ := streamsPositive.compare code reject 123 (.reg .r9) (.imm 1048576)
    7 .a 239 6 (word 64) 1048576 ((word 64).toNat ≤ 1048576)
    (by
      intro q running regs mem
      rw [regCmp q .r9 (.imm 1048576) 7 running (by decide), readImmQ, regs]
      rfl)
    (by
      intro flags
      simp only [cmpAbove, decide_eq_false_iff_not]
      change ¬(1048576 < (word 64).toNat) ↔ ((word 64).toNat ≤ 1048576); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨heapLoaded⟩ := streamsBounded.load code .r10 4 72 (by simp)
    (by decide) (by decide +kernel)
  obtain ⟨heapLower⟩ := heapLoaded.compare code reject 140 (.reg .r10) (.imm 65536)
    7 .b 222 6 (word 72) 65536 (65536 ≤ (word 72).toNat)
    (by
      intro q running regs mem
      rw [regCmp q .r10 (.imm 65536) 7 running (by decide), readImmQ, regs]
      rfl)
    (by
      intro flags
      simp only [cmpBelow, decide_eq_false_iff_not]
      change ¬((word 72).toNat < 65536) ↔ (65536 ≤ (word 72).toNat); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨limit40⟩ := heapLower.bound code 1099511627776 (by decide) (by decide +kernel)
  obtain ⟨heapUpper⟩ := limit40.compare code reject 159 (.reg .r10) (.reg .r11)
    3 .a 203 6 (word 72) 1099511627776 ((word 72).toNat ≤ 1099511627776)
    (by
      intro q running regs mem
      rw [regCmp q .r10 (.reg .r11) 3 running (by decide), readRegQ, regs]
      rfl)
    (by
      intro flags
      simp only [cmpAbove, decide_eq_false_iff_not]
      change ¬(1099511627776 < (word 72).toNat) ↔ ((word 72).toNat ≤ 1099511627776); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨mask⟩ := heapUpper.heapMask code
  obtain ⟨heapPower⟩ := mask.test code reject 172 .rax .r10 3 .ne 190 6
    ((word 72 - 1) &&& word 72 = 0) (by
      intro undef flags
      simp only [testNotEqual, decide_eq_false_iff_not, Regs.get, Regs.set]
      exact Classical.not_not)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨idleCheck⟩ := heapPower.compare code reject 182 (.mem {base := some .rdi, disp := 80}) (.reg .r11)
    4 .ae 180 6 (word 80) 1099511627776 ((word 80).toNat < 1099511627776)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 80 (.reg .r11) 4 running (by decide), readRegQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpNotBelow, decide_eq_false_iff_not]
      change ¬(1099511627776 ≤ (word 80).toNat) ↔ ((word 80).toNat < 1099511627776); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨handshakeLoaded⟩ := idleCheck.load code .rax 4 88 (by simp)
    (by decide) (by decide +kernel)
  obtain ⟨handshakePositive⟩ := handshakeLoaded.test code reject 195 .rax .rax 3 .e 167 6
    (0 < (word 88).toNat) (by
      intro undef flags
      simp only [testEqual, decide_eq_false_iff_not, Regs.get, Regs.set]
      rw [BitVec.and_self, zeroWord]; change ¬ (word 88).toNat = 0 ↔ _; omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨handshakeBounded⟩ := handshakePositive.compare code reject 204 (.reg .rax) (.reg .r11)
    3 .ae 158 6 (word 88) 1099511627776 ((word 88).toNat < 1099511627776)
    (by
      intro q running regs mem
      rw [regCmp q .rax (.reg .r11) 3 running (by decide), readRegQ, regs]
      rfl)
    (by
      intro flags
      simp only [cmpNotBelow, decide_eq_false_iff_not]
      change ¬(1099511627776 ≤ (word 88).toNat) ↔ ((word 88).toNat < 1099511627776); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨keepAliveCheck⟩ := handshakeBounded.compare code reject 214 (.mem {base := some .rdi, disp := 96}) (.reg .r11)
    4 .ae 148 6 (word 96) 1099511627776 ((word 96).toNat < 1099511627776)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 96 (.reg .r11) 4 running (by decide), readRegQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpNotBelow, decide_eq_false_iff_not]
      change ¬(1099511627776 ≤ (word 96).toNat) ↔ ((word 96).toNat < 1099511627776); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨limit60⟩ := keepAliveCheck.bound code 1152921504606846976 (by decide) (by decide +kernel)
  obtain ⟨maxDataCheck⟩ := limit60.compare code reject 234 (.mem {base := some .rdi, disp := 104}) (.reg .r11)
    4 .ae 128 6 (word 104) 1152921504606846976 ((word 104).toNat < 1152921504606846976)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 104 (.reg .r11) 4 running (by decide), readRegQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpNotBelow, decide_eq_false_iff_not]
      change ¬(1152921504606846976 ≤ (word 104).toNat) ↔ ((word 104).toNat < 1152921504606846976); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨streamDataCheck⟩ := maxDataCheck.compare code reject 240 (.mem {base := some .rdi, disp := 112}) (.reg .r11)
    4 .ae 122 2 (word 112) 1152921504606846976 ((word 112).toNat < 1152921504606846976)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 112 (.reg .r11) 4 running (by decide), readRegQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpNotBelow, decide_eq_false_iff_not]
      change ¬(1152921504606846976 ≤ (word 112).toNat) ↔ ((word 112).toNat < 1152921504606846976); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨maxStreamsCheck⟩ := streamDataCheck.compare code reject 246 (.mem {base := some .rdi, disp := 120}) (.reg .r11)
    4 .ae 116 2 (word 120) 1152921504606846976 ((word 120).toNat < 1152921504606846976)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 120 (.reg .r11) 4 running (by decide), readRegQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpNotBelow, decide_eq_false_iff_not]
      change ¬(1152921504606846976 ≤ (word 120).toNat) ↔ ((word 120).toNat < 1152921504606846976); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨queueCheck⟩ := maxStreamsCheck.compare code reject 256 (.mem {base := some .rdi, disp := 128}) (.imm 0)
    8 .e 106 2 (word 128) 0 (0 < (word 128).toNat)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 128 (.imm 0) 8 running (by decide), readImmQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpEqual, decide_eq_false_iff_not]
      rw [zeroWord]; omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨flagsCheck⟩ := queueCheck.compare code reject 266 (.mem {base := some .rdi, disp := 136}) (.imm 1)
    8 .a 96 2 (word 136) 1 ((word 136).toNat ≤ 1)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 136 (.imm 1) 8 running (by decide), readImmQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpAbove, decide_eq_false_iff_not]
      change ¬(1 < (word 136).toNat) ↔ ((word 136).toNat ≤ 1); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨updateCheck⟩ := flagsCheck.compare code reject 279 (.mem {base := some .rdi, disp := 184}) (.imm 8388608)
    11 .ae 83 2 (word 184) 8388608 ((word 184).toNat < 8388608)
    (by
      intro q running regs mem
      rw [memCmp q .rdi 184 (.imm 8388608) 11 running (by decide), readImmQ, regs, mem]
      rfl)
    (by
      intro flags
      simp only [cmpNotBelow, decide_eq_false_iff_not]
      change ¬(8388608 ≤ (word 184).toNat) ↔ ((word 184).toNat < 8388608); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨sentLoaded⟩ := updateCheck.load code .rax 7 144 (by simp)
    (by decide) (by decide +kernel)
  obtain ⟨sentLower⟩ := sentLoaded.compare code reject 292 (.reg .rax) (.imm 16)
    4 .b 70 2 (word 144) 16 (16 ≤ (word 144).toNat)
    (by
      intro q running regs mem
      rw [regCmp q .rax (.imm 16) 4 running (by decide), readImmQ, regs]
      rfl)
    (by
      intro flags
      simp only [cmpBelow, decide_eq_false_iff_not]
      change ¬((word 144).toNat < 16) ↔ (16 ≤ (word 144).toNat); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨sentUpper⟩ := sentLower.compare code reject 300 (.reg .rax) (.imm 65536)
    6 .a 62 2 (word 144) 65536 ((word 144).toNat ≤ 65536)
    (by
      intro q running regs mem
      rw [regCmp q .rax (.imm 65536) 6 running (by decide), readImmQ, regs]
      rfl)
    (by
      intro flags
      simp only [cmpAbove, decide_eq_false_iff_not]
      change ¬(65536 < (word 144).toNat) ↔ ((word 144).toNat ≤ 65536); omega)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  let conditions : ∀ {p fuel regs}, Checked base s p 300 fuel regs → Prop :=
    fun {p} {_} {_} _ => p ↔ valid c
  have correct : conditions sentUpper := by
    change _ ↔ valid c
    simp only [Regs.set, c, valid, config, configPrefix, wordAt, zero]
    have sizeWord : s.mem.readSize .q s.regs.rdi = word 0 := by
      change s.mem.readSize .q s.regs.rdi = s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 0)
      rw [zero]
    have keyWord : s.mem.readSize .q (s.regs.rdi + 16) = word 16 := rfl
    have versionNat : word 8 = 1 ↔ (word 8).toNat = 1 := asNat _ 1 (by decide)
    have keyOne : word 16 = 1 ↔ (word 16).toNat = 1 := asNat _ 1 (by decide)
    have keyTwo : word 16 = 2 ↔ (word 16).toNat = 2 := asNat _ 2 (by decide)
    simp only [sizeWord, keyWord, versionNat, keyOne, keyTwo, Nat.reducePow]
    by_cases heapOK : 0 < (word 72).toNat
    · rw [BitVec.and_comm (word 72 - 1) (word 72), powerTest_exact (word 72) heapOK]
      constructor
      · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨size, version⟩, key⟩, connPositive⟩, connBound⟩, streamPositive⟩, streamBound⟩, heapLower⟩, heapUpper⟩, heapPower⟩, idle⟩, handshakePositive⟩, handshakeBound⟩, keepAlive⟩, maxData⟩, streamData⟩, maxStreams⟩, queue⟩, flags⟩, keyUpdate⟩, sentLower⟩, sentUpper⟩
        exact ⟨size, version, key, ⟨connPositive, connBound⟩, ⟨streamPositive, streamBound⟩, ⟨heapLower, heapUpper, heapPower⟩, idle, ⟨handshakePositive, handshakeBound⟩, keepAlive, maxData, streamData, maxStreams, queue, flags, ⟨sentLower, sentUpper⟩, keyUpdate⟩
      · rintro ⟨size, version, key, ⟨connPositive, connBound⟩, ⟨streamPositive, streamBound⟩, ⟨heapLower, heapUpper, heapPower⟩, idle, ⟨handshakePositive, handshakeBound⟩, keepAlive, maxData, streamData, maxStreams, queue, flags, ⟨sentLower, sentUpper⟩, keyUpdate⟩
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨size, version⟩, key⟩, connPositive⟩, connBound⟩, streamPositive⟩, streamBound⟩, heapLower⟩, heapUpper⟩, heapPower⟩, idle⟩, handshakePositive⟩, handshakeBound⟩, keepAlive⟩, maxData⟩, streamData⟩, maxStreams⟩, queue⟩, flags⟩, keyUpdate⟩, sentLower⟩, sentUpper⟩
    · have heapTooSmall : ¬65536 ≤ (word 72).toNat := by omega
      constructor
      · intro assumptions
        exact (heapTooSmall assumptions.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2).elim
      · intro assumptions
        exact (heapTooSmall assumptions.2.2.2.2.2.1.1).elim
  refine ⟨sentUpper.trace, sentUpper.state, sentUpper.fetched, ?_,
    fun h => sentUpper.pcPass (correct.mpr h), fun h => sentUpper.pcFail (fun h' => h (correct.mp h')),
    sentUpper.memory, sentUpper.running, sentUpper.saved, sentUpper.stack,
    sentUpper.ambientState, ?_⟩
  · exact Nat.le_trans sentUpper.bounded (by decide)
  · intro good
    rw [sentUpper.registers (correct.mpr good)]
    simp only [Regs.set, c, config, wordAt]
    exact ⟨trivial, rfl, rfl, rfl⟩

end Quic.Layout.X86_64

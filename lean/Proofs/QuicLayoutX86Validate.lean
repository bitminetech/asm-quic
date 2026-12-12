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

end Quic.Layout.X86_64

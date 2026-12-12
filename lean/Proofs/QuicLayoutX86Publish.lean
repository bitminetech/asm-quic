import Proofs.QuicLayoutX86Core

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem lowMultiply (a b : Address) (ra : a.toNat < 2^63) (rb : b.toNat < 2^63)
    (product : a.toNat * b.toNat < 2^64) :
    (Value.imulPair .q a b).1 = a * b := by
  have sign (v : Address) (bounded : v.toNat < 2^63) : Value.msb .q v = false := by
    apply Bool.eq_false_iff.mpr
    intro bit
    have n : v.toNat.testBit 63 = true := by
      simpa only [Value.msb, Size.bits, show 64 - 1 = 63 by decide, BitVec.getLsbD] using bit
    rw [Nat.testBit_lt_two_pow bounded] at n
    cases n
  have signed (v : Address) (bound : v.toNat < 2^63) : Value.sval .q v = (v.toNat : Int) := by
    have mask : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
    simp [Value.sval, sign v bound, Value.uval, Value.trunc, Size.mask, mask]
  have wide : (a.toNat * b.toNat : Int) < 2^128 := by
    have small : (a.toNat * b.toNat : Int) < 2^64 := by exact_mod_cast product
    omega
  unfold Value.imulPair
  rw [signed a ra, signed b rb]
  have positive : (0 : Int) ≤ (a.toNat : Int) * (b.toNat : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  simp only [Size.bits]
  rw [show (2 : Int) ^ (2 * 64) = 2 ^ 128 by decide]
  rw [Int.emod_eq_of_lt positive wide]
  simp only [← Int.natCast_mul, Int.toNat_natCast, Nat.mod_eq_of_lt product]
  exact (BitVec.ofNat_mul _ _).trans (by simp [BitVec.ofNat_toNat, BitVec.setWidth_eq])

private theorem imulRegs (s : Cpu) (dst src : GPR) (constant : Address) (len : Nat)
    (live : s.ms = none) :
    (step ⟨.imulr .q dst (.reg src) (some constant), len⟩ s).regs =
      (s.setReg .q dst (Value.imulPair .q (s.regs.get src) constant).1).regs := by
  have mask : constant &&& 18446744073709551615#64 = constant := BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, imulrEncodable, show (Size.q != Size.b) = true by decide, readRegQ,
    Value.trunc, Size.mask, mask, Cpu.setRip, Cpu.setReg, Cpu.setFlags]

private theorem imulFacts (s : Cpu) (dst src : GPR) (constant : Address) (len : Nat)
    (live : s.ms = none) :
    let t := step ⟨.imulr .q dst (.reg src) (some constant), len⟩ s
    t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 len ∧
    ambient t = ambient s := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, imulrEncodable,
    show (Size.q != Size.b) = true by decide, Cpu.setRip, Cpu.setReg, Cpu.setFlags,
    ambient, Cpu.undefBit, Flags.mulFlags]

private theorem addRegs (s : Cpu) (dst : GPR) (constant : Address) (len : Nat)
    (live : s.ms = none) :
    step ⟨.bin .add .q (.reg dst) (.imm constant), len⟩ s =
      ((s.setFlags (Flags.add .q (s.regs.get dst) constant s.flags)).setReg .q dst
        (s.regs.get dst + constant)).setRip (s.rip + BitVec.ofNat 64 len) := by
  have mask : (s.regs.get dst + constant) &&& 18446744073709551615#64 = s.regs.get dst + constant :=
    BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, readRegQ, readImmQ,
    Cpu.writeOperand, Flags.addResult, Value.trunc, Size.mask, mask]

private theorem andRegs (s : Cpu) (dst : GPR) (constant : Address) (len : Nat)
    (live : s.ms = none) :
    step ⟨.bin .and .q (.reg dst) (.imm constant), len⟩ s =
      (((s.undefBit.2).setFlags (Flags.logic .q (s.regs.get dst &&& constant) s.undefBit.1 s.flags)).setReg .q dst (s.regs.get dst &&& constant)).setRip (s.rip + BitVec.ofNat 64 len) := by
  have mask : (s.regs.get dst &&& constant) &&& 18446744073709551615#64 = s.regs.get dst &&& constant :=
    BitVec.and_allOnes
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, readRegQ, readImmQ,
    Cpu.writeOperand, Value.trunc, Size.mask, mask]

private theorem leaRegs (s : Cpu) (dst base index : GPR) (constant : Address) (len : Nat)
    (live : s.ms = none) :
    step ⟨.lea .q dst { base := some base, index := some index, disp := constant }, len⟩ s =
      (s.setReg .q dst (s.regs.get base + s.regs.get index + constant)).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Ea.offset, Scale.toVal]

private theorem addAt (base : Address) (s : Cpu) (off len : Nat)
    (ip : s.rip = base + BitVec.ofNat 64 off) :
    s.rip + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
  rw [ip, BitVec.ofNat_add, BitVec.add_assoc]

/-- Fetch and execute the six layout arithmetic instructions before publication. -/
theorem calculatePrefix {base : Address} {s : Cpu}
    (image : memoryImage base s.mem = x86Image) (live : s.ms = none)
    (pc : s.rip = base + 300)
    (connections : s.regs.r8.toNat < 2^16) (streams : s.regs.r9.toNat ≤ 2^20) :
    ∃ trace t, BeforeReturn base s trace t ∧ trace.length = 6 ∧
      t.rip = base + 334 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs.rax = totalWord s.regs.r8 s.regs.r9 s.regs.r10 ∧
      t.regs.rdx = streamWord s.regs.r8 ∧ t.regs.rcx = heapWord s.regs.r8 s.regs.r9 ∧
      t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp ∧
      nonvolatile t = nonvolatile s ∧ ambient t = ambient s := by
  let i1 : Instr := ⟨.imulr .q .rdx (.reg .r8) (some 2520),7⟩
  let a1 := step i1 s
  have effect1 := imulRegs s .rdx .r8 2520 7 live
  have facts1 := imulFacts s .rdx .r8 2520 7 live
  have mem1 : a1.mem = s.mem := facts1.1
  have live1 : a1.ms = none := facts1.2.1
  have pc1 : a1.rip = base + 307 :=
    facts1.2.2.1.trans (addAt base s 300 7 pc)
  have image1 : memoryImage base a1.mem = x86Image := by rw [mem1]; exact image
  have path1 : BeforeReturn base s [observe s i1] a1 :=
    BeforeReturn.atOffset 300 image live pc (by decide) (by decide +kernel)
      (by decide) rfl
  let i2 : Instr := ⟨.bin .add .q (.reg .rdx) (.imm 1480),7⟩
  let a2 := step i2 a1
  have effect2 := addRegs a1 .rdx 1480 7 live1
  have step2 : a2 = _ := effect2
  have mem2 : a2.mem = a1.mem := by rw [step2]; rfl
  have live2 : a2.ms = none := by rw [step2]; exact live1
  have pc2 : a2.rip = base + 314 := by
    rw [step2]
    exact addAt base a1 307 7 pc1
  have image2 : memoryImage base a2.mem = x86Image := by rw [mem2]; exact image1
  have path2 : BeforeReturn base a1 [observe a1 i2] a2 :=
    BeforeReturn.atOffset 307 image1 live1 pc1 (by decide) (by decide +kernel)
      (by decide) rfl
  let i3 : Instr := ⟨.imulr .q .rcx (.reg .r9) (some 352),7⟩
  let a3 := step i3 a2
  have effect3 := imulRegs a2 .rcx .r9 352 7 live2
  have facts3 := imulFacts a2 .rcx .r9 352 7 live2
  have mem3 : a3.mem = a2.mem := facts3.1
  have live3 : a3.ms = none := facts3.2.1
  have pc3 : a3.rip = base + 321 :=
    facts3.2.2.1.trans (addAt base a2 314 7 pc2)
  have image3 : memoryImage base a3.mem = x86Image := by rw [mem3]; exact image2
  have path3 : BeforeReturn base a2 [observe a2 i3] a3 :=
    BeforeReturn.atOffset 314 image2 live2 pc2 (by decide) (by decide +kernel)
      (by decide) rfl
  let i4 : Instr := ⟨.lea .q .rcx { base := some .rcx, index := some .rdx, disp := 63 },5⟩
  let a4 := step i4 a3
  have effect4 := leaRegs a3 .rcx .rcx .rdx 63 5 live3
  have step4 : a4 = _ := effect4
  have mem4 : a4.mem = a3.mem := by rw [step4]; rfl
  have live4 : a4.ms = none := by rw [step4]; exact live3
  have pc4 : a4.rip = base + 326 := by
    rw [step4]
    exact addAt base a3 321 5 pc3
  have image4 : memoryImage base a4.mem = x86Image := by rw [mem4]; exact image3
  have path4 : BeforeReturn base a3 [observe a3 i4] a4 :=
    BeforeReturn.atOffset 321 image3 live3 pc3 (by decide) (by decide +kernel)
      (by decide) rfl
  let i5 : Instr := ⟨.bin .and .q (.reg .rcx) (.imm (-64)),4⟩
  let a5 := step i5 a4
  have effect5 := andRegs a4 .rcx (-64) 4 live4
  have step5 : a5 = _ := effect5
  have mem5 : a5.mem = a4.mem := by rw [step5]; rfl
  have live5 : a5.ms = none := by rw [step5]; exact live4
  have pc5 : a5.rip = base + 330 := by
    rw [step5]
    exact addAt base a4 326 4 pc4
  have image5 : memoryImage base a5.mem = x86Image := by rw [mem5]; exact image4
  have path5 : BeforeReturn base a4 [observe a4 i5] a5 :=
    BeforeReturn.atOffset 326 image4 live4 pc4 (by decide) (by decide +kernel)
      (by decide) rfl
  let i6 : Instr := ⟨.lea .q .rax { base := some .rcx, index := some .r10 },4⟩
  let a6 := step i6 a5
  have effect6 := leaRegs a5 .rax .rcx .r10 0 4 live5
  have step6 : a6 = _ := effect6
  have mem6 : a6.mem = a5.mem := by rw [step6]; rfl
  have live6 : a6.ms = none := by rw [step6]; exact live5
  have pc6 : a6.rip = base + 334 := by
    rw [step6]
    exact addAt base a5 330 4 pc5
  have path6 : BeforeReturn base a5 [observe a5 i6] a6 :=
    BeforeReturn.atOffset 330 image5 live5 pc5 (by decide) (by decide +kernel)
      (by decide) rfl
  have lowConn : (Value.imulPair .q s.regs.r8 2520).1 = s.regs.r8 * 2520 :=
    lowMultiply _ _ (by omega) (by decide) (by change s.regs.r8.toNat * 2520 < 2^64; omega)
  have lowStream : (Value.imulPair .q s.regs.r9 352).1 = s.regs.r9 * 352 :=
    lowMultiply _ _ (by omega) (by decide) (by change s.regs.r9.toNat * 352 < 2^64; omega)
  have allMem := mem6.trans (mem5.trans (mem4.trans (mem3.trans (mem2.trans mem1))))
  have regs1 : a1.regs = (s.setReg .q .rdx (s.regs.r8 * 2520)).regs := by
    rw [show a1.regs = _ from effect1, show s.regs.get .r8 = s.regs.r8 from rfl, lowConn]
  have regs2 : a2.regs = s.regs.set .rdx (streamWord s.regs.r8) := by
    rw [step2]
    simp [Cpu.setReg, Cpu.setRip, Cpu.setFlags, regs1, Regs.get, Regs.set, streamWord, BitVec.add_comm]
  have regs3 : a3.regs = (a2.setReg .q .rcx (s.regs.r9 * 352)).regs := by
    rw [show a3.regs = _ from effect3]
    have r9 : a2.regs.get .r9 = s.regs.r9 := by
      rw [regs2]
      rfl
    rw [r9, lowStream]
  refine ⟨_, a6, path1.join (path2.join (path3.join (path4.join (path5.join path6)))),
    rfl, pc6, allMem, live6, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [step6, step5, step4, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      regs3, regs2, Cpu.undefBit_regs, Regs.get, Regs.set, Value.writeView,
      streamWord, heapWord, totalWord, BitVec.add_assoc, BitVec.add_comm,
      nonvolatile, ambient, Cpu.undefBit, Flags.add, Flags.logic, Flags.fromResult]
  all_goals try bv_omega
  have ambient2 : ambient a2 = ambient a1 := by
    simp [step2, Cpu.setReg, Cpu.setRip, Cpu.setFlags, ambient, Flags.add, Flags.fromResult]
  simpa [ambient] using facts3.2.2.2.trans (ambient2.trans facts1.2.2.2)

private theorem writeNOutside (m : Mem) (address destination value : Address) (n : Nat)
    (outside : ∀ i, i < n → address ≠ destination + BitVec.ofNat 64 i) :
    (m.writeN destination value n).read address = m.read address := by
  induction n generalizing m destination value with
  | zero => rfl
  | succ n ih =>
    have first : address ≠ destination := by simpa using outside 0 (by omega)
    have rest : ∀ i, i < n → address ≠ destination + 1 + BitVec.ofNat 64 i := by
      intro i hi equal
      have next := outside (i + 1) (by omega)
      rw [BitVec.ofNat_add] at next
      apply next
      bv_omega
    simp only [Mem.writeN]
    rw [ih _ _ _ rest, Mem.read_write_ne _ _ _ _ first]

private theorem storeEffect (s : Cpu) (source : Operand) (offset : Address) (len : Nat)
    (live : s.ms = none) (notMemory : source.isMem = false) :
    step ⟨.mov .q (.mem {base := some .rsi, disp := offset}) source, len⟩ s =
      { s with
        mem := s.mem.writeSize .q (s.regs.rsi + offset)
          (s.readOperand .q (s.rip + BitVec.ofNat 64 len) source)
        rip := s.rip + BitVec.ofNat 64 len } := by
  cases source with
  | mem => simp [Operand.isMem] at notMemory
  | reg | imm =>
    simp [step, Cpu.stopped, Op.lockIllegal, live, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem,
      Cpu.setRip, Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask]

theorem storeAt {base : Address} {s : Cpu} (off : Nat)
    (offset : Address) (source : Operand) (len : Nat)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 off)
    (code : memoryImage base s.mem = x86Image)
    (fits : off < 2^64) (notMemory : source.isMem = false)
    (decodeStore : decode (x86Image.drop off) =
      some ⟨.mov .q (.mem {base := some .rsi, disp := offset}) source, len⟩)
    (codeApart : ∀ i j, i < x86Image.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ (s.regs.rsi + offset) + BitVec.ofNat 64 j)
    (stackApart : ∀ i j, i < 8 → j < 8 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ (s.regs.rsi + offset) + BitVec.ofNat 64 j) :
    ∃ trace t,
      BeforeReturn base s trace t ∧ trace.length = 1 ∧
      t.rip = base + BitVec.ofNat 64 (off + len) ∧
      t.mem = s.mem.writeSize .q (s.regs.rsi + offset)
        (s.readOperand .q (s.rip + BitVec.ofNat 64 len) source) ∧
      t.regs = s.regs ∧ t.ms = none ∧
      memoryImage base t.mem = x86Image ∧
      t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp ∧ ambient t = ambient s := by
  let instruction : Instr := ⟨.mov .q (.mem {base := some .rsi, disp := offset}) source, len⟩
  let value := s.readOperand .q (s.rip + BitVec.ofNat 64 len) source
  let t : Cpu := { s with
    mem := s.mem.writeSize .q (s.regs.rsi + offset) value
    rip := s.rip + BitVec.ofNat 64 len }
  refine ⟨[observe s instruction], t, ?_, rfl, addAt base s off len pc, rfl, rfl, live, ?_, ?_, rfl⟩
  · exact BeforeReturn.atOffset off code live pc fits decodeStore (by intro h; cases h)
      (storeEffect s source offset len live notMemory)
  · rw [← code]
    apply List.map_congr_left
    intro i found
    change UInt8.ofBitVec ((s.mem.writeN (s.regs.rsi + offset) value 8).read
      (base + BitVec.ofNat 64 i)) = _
    rw [writeNOutside]
    intro j hj
    exact codeApart i j (List.mem_range.mp found) hj
  · apply Mem.readN_congr
    intro i hi
    exact writeNOutside _ _ _ _ 8 (fun j hj => stackApart i j hi hj)

/-- Publish the four layout words and return through the saved continuation. -/
theorem publishTail {base : Address} {s : Cpu}
    (live : s.ms = none) (pc : s.rip = base + 334)
    (code : memoryImage base s.mem = x86Image)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (outCode : ∀ i j, i < x86Image.length → j < 32 →
      base + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j)
    (outStack : ∀ i j, i < 8 → j < 32 →
      s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rsi + BitVec.ofNat 64 j) :
    ∃ trace t, Fetched base s trace t ∧ trace.length = 6 ∧
      t.mem =
        Mem.writeSize (Mem.writeSize (Mem.writeSize (s.mem.writeSize .q s.regs.rsi s.regs.rax)
          .q (s.regs.rsi + 8) 1480) .q (s.regs.rsi + 16) s.regs.rdx) .q (s.regs.rsi + 24) s.regs.rcx ∧
      t.regs = {s.regs with rax := 0, rsp := s.regs.rsp + 8} ∧
      ambient t = ambient s ∧ t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none := by
  have codeAt (q : Cpu) (regs : q.regs = s.regs) (off : Nat) (within : off ≤ 24) :
      ∀ i j, i < x86Image.length → j < 8 →
        base + BitVec.ofNat 64 i ≠ (q.regs.rsi + BitVec.ofNat 64 off) + BitVec.ofNat 64 j := by
    intro i j hi hj
    rw [regs, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outCode i (off+j) hi (by omega)
  have stackAt (q : Cpu) (regs : q.regs = s.regs) (off : Nat) (within : off ≤ 24) :
      ∀ i j, i < 8 → j < 8 →
        q.regs.rsp + BitVec.ofNat 64 i ≠ (q.regs.rsi + BitVec.ofNat 64 off) + BitVec.ofNat 64 j := by
    intro i j hi hj
    rw [regs, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outStack i (off+j) hi (by omega)
  obtain ⟨tr1, s1, path1, len1, pc1, mem1, regs1, live1, code1, stack1, ambient1⟩ :=
    storeAt 334 0 (.reg .rax) 3 live pc code (by decide) (by decide)
      (by decide +kernel) (codeAt s rfl 0 (by decide))
      (stackAt s rfl 0 (by decide))
  have allRegs1 : s1.regs = s.regs := regs1
  obtain ⟨tr2, s2, path2, len2, pc2, mem2, regs2, live2, code2, stack2, ambient2⟩ :=
    storeAt 337 8 (.imm 1480) 8 live1 pc1 code1 (by decide) (by decide)
      (by decide +kernel) (codeAt s1 allRegs1 8 (by decide))
      (stackAt s1 allRegs1 8 (by decide))
  have allRegs2 : s2.regs = s.regs := regs2.trans allRegs1
  obtain ⟨tr3, s3, path3, len3, pc3, mem3, regs3, live3, code3, stack3, ambient3⟩ :=
    storeAt 345 16 (.reg .rdx) 4 live2 pc2 code2 (by decide) (by decide)
      (by decide +kernel) (codeAt s2 allRegs2 16 (by decide))
      (stackAt s2 allRegs2 16 (by decide))
  have allRegs3 : s3.regs = s.regs := regs3.trans allRegs2
  obtain ⟨tr4, s4, path4, len4, pc4, mem4, regs4, live4, code4, stack4, ambient4⟩ :=
    storeAt 349 24 (.reg .rcx) 4 live3 pc3 code3 (by decide) (by decide)
      (by decide +kernel) (codeAt s3 allRegs3 24 (by decide))
      (stackAt s3 allRegs3 24 (by decide))
  have allRegs4 : s4.regs = s.regs := regs4.trans allRegs3
  let clear : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩
  let s5 := step clear s4
  have cleared : s5.regs = {s4.regs with rax := 0} ∧ s5.mem = s4.mem ∧
      s5.ms = none ∧ s5.rip = base + 355 ∧ ambient s5 = ambient s4 := by
    simp [s5, clear, step, Cpu.stopped, Op.lockIllegal, live4, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView, Flags.logic,
      Flags.fromResult, pc4, ambient, BitVec.add_assoc]
  obtain ⟨regs5, mem5, live5, pc5, ambient5⟩ := cleared
  have path5 : BeforeReturn base s4 [observe s4 clear] s5 :=
    BeforeReturn.atOffset 353 code4 live4 pc4 (by decide) (by decide +kernel) (by decide) rfl
  have code5 : memoryImage base s5.mem = x86Image := mem5 ▸ code4
  have stack5 : s5.mem.readSize .q s5.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [regs5, mem5]
    exact stack4.trans (stack3.trans (stack2.trans stack1))
  let t := (s5.setReg .q .rsp (s5.regs.rsp + 8)).setRip (s5.mem.readSize .q s5.regs.rsp)
  have last : Fetched base s5 [observe s5 ⟨.ret,1⟩] t :=
    returnAt 355 code5 live5 pc5 (by decide) (by decide +kernel) (stack5 ▸ canonicalReturn)
  refine ⟨_, t, (path1.join (path2.join (path3.join (path4.join path5)))).thenReturn last,
    ?_, ?_, ?_, ?_, stack5, live5⟩
  · simp [len1, len2, len3, len4]
  · change s5.mem = _
    rw [mem5, mem4, mem3, mem2, mem1, readRegQ, readImmQ, readRegQ, readRegQ,
      allRegs1, allRegs2, allRegs3]
    have dest : s.regs.rsi + (0 : Address) = s.regs.rsi := BitVec.add_zero _
    simp only [Regs.get, dest]
  · simp [t, Cpu.setReg, Cpu.setRip, regs5, allRegs4, Regs.set, Value.writeView]
  · exact ambient5.trans (ambient4.trans (ambient3.trans (ambient2.trans ambient1)))

end Quic.Layout.X86_64

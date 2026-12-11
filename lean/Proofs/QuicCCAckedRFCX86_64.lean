import Requirements.QuicCCAckedRFCX86_64
import Proofs.QuicCCAckedX86_64

namespace Quic.CCAckedRFC.X86_64

open X86 Quic.CCAcked

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

private theorem allOnes (x : BitVec 64) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

private abbrev readReg (s : Cpu) (r : GPR) : Word := s.regs.get r

private def atPC (base : Word) (off : Nat) (s : Cpu) : Cpu :=
  { s with rip := relativeAddress base off }

private def advance (n : Nat) (s : Cpu) : Cpu :=
  { s with rip := s.rip + BitVec.ofNat 64 n }

private def writeReg (s : Cpu) (r : GPR) (v : Word) : Cpu :=
  { s with regs := s.regs.set r v }

private def putFlags (s : Cpu) (f : Flags) : Cpu := { s with flags := f }

private theorem advanceAt (base : Word) (n len : Nat) (s : Cpu) (pc : s.rip = relativeAddress base n) :
    advance len s = atPC base (n + len) s := by
  simp only [advance, atPC, pc, relativeAddress, BitVec.ofNat_add, BitVec.add_assoc]

private theorem jumpAt (base : Word) (n len dest : Nat) (disp : Word) (s : Cpu)
    (pc : s.rip = relativeAddress base n)
    (hn : BitVec.ofNat 64 n + BitVec.ofNat 64 len + disp = BitVec.ofNat 64 dest) :
    { s with rip := s.rip + BitVec.ofNat 64 len + disp } = atPC base dest s := by
  have summed := congrArg (fun v => base + v) hn
  simp only [atPC, pc, relativeAddress, BitVec.add_assoc]
  have reduced := by simpa only [BitVec.add_assoc] using summed
  rw [reduced]

private theorem movMem (s : Cpu) (d b : GPR) (disp : Word) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.mem {base := some b, disp := disp}), n⟩ s =
      advance n (writeReg s d (s.mem.readSize .q (readReg s b + disp))) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, advance, writeReg,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, allOnes]

private theorem jccStep (s : Cpu) (cc : Cc) (len : Nat) (disp : Word) (live : s.ms = none)
    (ok : canonical (s.rip + BitVec.ofNat 64 len + disp) = true) :
    step ⟨.jcc cc disp, len⟩ s =
      { s with rip := if cc.eval s.flags then s.rip + BitVec.ofNat 64 len + disp
                      else s.rip + BitVec.ofNat 64 len } := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRipChecked, ok, Cpu.setRip]
  split <;> rfl

private theorem branchAt (base : Word) (s : Cpu) (cc : Cc) (off len dest : Nat) (disp : Word)
    (live : s.ms = none) (pc : s.rip = relativeAddress base off)
    (hn : BitVec.ofNat 64 off + BitVec.ofNat 64 len + disp = BitVec.ofNat 64 dest)
    (can : canonical (relativeAddress base dest) = true) :
    step ⟨.jcc cc disp, len⟩ s = atPC base (if cc.eval s.flags then dest else off + len) s := by
  have jump := jumpAt base off len dest disp s pc hn
  have target : s.rip + BitVec.ofNat 64 len + disp = relativeAddress base dest :=
    congrArg Cpu.rip jump
  rw [jccStep s cc len disp live (by rw [target]; exact can)]
  by_cases h : cc.eval s.flags
  · simp only [if_pos h]
    exact jump
  · simp only [if_neg h]
    exact advanceAt base off len s pc

private theorem truncIdem (sz : Size) (v : Word) : Value.trunc sz (Value.trunc sz v) = Value.trunc sz v := by
  cases sz <;> simp [Value.trunc, BitVec.and_assoc]

private theorem testReg (s : Cpu) (sz : Size) (r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .test sz (.reg r) (.reg r), n⟩ s =
      let (af, t) := s.undefBit
      advance n (putFlags t (Flags.logic sz (Value.trunc sz (readReg s r)) af s.flags)) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, advance, putFlags,
    truncIdem]

private theorem zeroFlags (sz : Size) (f : Flags) (v : Word) (af : Bool) :
    (Flags.logic sz (Value.trunc sz v) af f).zf = (Value.trunc sz v == 0) := by
  simp [Flags.logic, Flags.fromResult, Value.isZero, truncIdem]

private theorem clearReg (s : Cpu) (r : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg r) (.reg r), n⟩ s =
      let (af, t) := s.undefBit
      advance n (writeReg (putFlags t (Flags.logic .d 0 af s.flags)) r 0) := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Oracle.draw, advance, putFlags,
    Cpu.writeOperand, Cpu.setReg, Value.trunc, Value.writeView, Size.mask, writeReg]

private theorem retStep (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step ⟨.ret, 1⟩ s =
      {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, target, Value.writeView]

private def decoded (n : Nat) : Instr := (decodeGate (gate.drop n)).getD ⟨.ret, 1⟩

private def loadFlag (base : Word) (s : Cpu) : Cpu := atPC base 3 (writeReg s .rax (underused s))

private def testFlag (base : Word) (s : Cpu) : Cpu :=
  let loaded := loadFlag base s
  let (af, sampled) := loaded.undefBit
  atPC base 6 (putFlags sampled (Flags.logic .q (Value.trunc .q (underused s)) af loaded.flags))

private def branchFlag (base : Word) (s : Cpu) (offset : Nat) : Cpu :=
  atPC base offset (testFlag base s)

private def cleared (base : Word) (s : Cpu) : Cpu :=
  let stopped := branchFlag base s 8
  let (af, sampled) := stopped.undefBit
  atPC base 10 (writeReg (putFlags sampled (Flags.logic .d 0 af stopped.flags)) .rax 0)

private def returned (base : Word) (s : Cpu) : Cpu :=
  let u := cleared base s
  { u with regs := {u.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp }

private theorem one (base : Word) (s t : Cpu) (n : Nat) (h : n < 2^64)
    (image : gateImage base s.mem = gate) (live : s.ms = none) (pc : s.rip = relativeAddress base n)
    (found : decodeGate (gate.drop n) = some (decoded n))
    (run : step (decoded n) s = t) {trace : List TraceEvent} {u : Cpu}
    (remaining : Fetched base t trace u) :
    Fetched base s (CCAcked.X86_64.observe s (decoded n) :: trace) u := by
  have offset : (s.rip - base).toNat = n := by
    rw [pc, relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have fetched : gateFetch base s = some (decoded n) := by
    simpa only [gateFetch, image, offset] using found
  exact Fetched.next live fetched (run ▸ remaining)

private theorem execLoad (base : Word) (s : Cpu) (e : Entry base s) :
    step (decoded 0) s = loadFlag base s := by
  change step ⟨.mov .q (.reg .rax) (.mem { base := some .rcx }), 3⟩ s = _
  rw [movMem s .rax .rcx 0 3 e.body.running]
  simp [readReg, advance, writeReg, loadFlag, atPC, e.pc, relativeAddress, underused, underusedPtr, Regs.get]

private theorem execTest (base : Word) (s : Cpu) (live : s.ms = none) :
    step (decoded 3) (loadFlag base s) = testFlag base s := by
  change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ (loadFlag base s) = _
  rw [testReg (loadFlag base s) .q .rax 3 live]
  simp [readReg, loadFlag, testFlag, atPC, writeReg, Regs.set, Regs.get, Cpu.undefBit,
    advance, putFlags, relativeAddress, BitVec.add_assoc]

private theorem testZero (base : Word) (s : Cpu) :
    Cc.eval .e (testFlag base s).flags = decide (underused s = 0#64) := by
  change (Flags.logic .q (Value.trunc .q (underused s)) _ _).zf = _
  rw [zeroFlags]
  simp [Value.trunc, Size.mask, allOnes, beq_iff_eq]
  by_cases h : underused s = 0#64 <;> simp [h]

private theorem execBranch (base : Word) (s : Cpu) (e : Entry base s) :
    step (decoded 6) (testFlag base s) =
      if underused s = 0#64 then branchFlag base s 11 else branchFlag base s 8 := by
  change step ⟨.jcc .e 3, 2⟩ (testFlag base s) = _
  have target : canonical (relativeAddress base 11) = true := by
    simpa [bodyBase, relativeAddress] using e.body.canonicalCode 0 (by decide)
  rw [branchAt base (testFlag base s) .e 6 2 11 3 e.body.running rfl (by decide) target, testZero]
  split <;> simp_all [branchFlag]

private theorem execClear (base : Word) (s : Cpu) (live : s.ms = none) :
    step (decoded 8) (branchFlag base s 8) = cleared base s := by
  change step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (branchFlag base s 8) = _
  rw [clearReg (branchFlag base s 8) .rax 2 live]
  simp [cleared, branchFlag, atPC, advance, relativeAddress, Cpu.undefBit, putFlags,
    writeReg, BitVec.add_assoc]

private theorem execReturn (base : Word) (s : Cpu) (e : Entry base s) :
    step (decoded 10) (cleared base s) = returned base s := by
  change step ⟨.ret, 1⟩ (cleared base s) = _
  rw [retStep (cleared base s) e.body.running e.body.returnAddress]
  rfl

private theorem bodyEntry (base : Word) (s : Cpu) (e : Entry base s) :
    CCAcked.X86_64.Entry (bodyBase base) (branchFlag base s 11) := by
  have entry := e.body
  cases entry
  constructor <;> assumption

private theorem contract : Contract := by
  intro base s e
  have live : s.ms = none := e.body.running
  let load := loadFlag base s
  let test := testFlag base s
  have prepend {t : Cpu} {tail : List TraceEvent}
      (h : Fetched base (if underused s = 0#64 then branchFlag base s 11 else branchFlag base s 8) tail t) :
      Fetched base s ([(base, some (underusedPtr s, 8), none),
        (relativeAddress base 3, none, none), (relativeAddress base 6, none, none)] ++ tail) t := by
    have branchStep := one base test _ 6 (by decide) e.gateLoaded live rfl rfl (execBranch base s e) h
    have testStep := one base load test 3 (by decide) e.gateLoaded live rfl rfl (execTest base s live) branchStep
    have pc : s.rip = relativeAddress base 0 := by simpa [relativeAddress] using e.pc
    have loadStep := one base s load 0 (by decide) e.gateLoaded live pc rfl (execLoad base s e) testStep
    have obs : CCAcked.X86_64.observe s (decoded 0) = (base, some (underusedPtr s, 8), none) := by
      simp [CCAcked.X86_64.observe, decoded, decodeGate, gate, e.pc, underusedPtr, Ea.addr, Ea.offset, Regs.get]
    rw [obs] at loadStep
    exact loadStep
  by_cases flag : underused s = 0#64
  · have regular : underused s = 0 := flag
    obtain ⟨t, steps, mem, ret, bound⟩ :=
      CCAcked.X86_64.quic_cc_acked.equal.callingConvention _ _ (bodyEntry base s e)
    have traceEq : CCAcked.X86_64.expectedTrace (bodyBase base) (branchFlag base s 11) =
        CCAcked.X86_64.expectedTrace (bodyBase base) s := rfl
    rw [traceEq] at steps bound
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · simpa only [expectedTrace, if_pos flag] using prepend (by rw [if_pos flag]; exact .body rfl steps)
    · simpa only [referenceMemory, if_pos flag] using mem
    · obtain ⟨pc, sp, status, regs, running, ambient⟩ := ret
      refine ⟨pc, sp, ?_, ?_, running, ?_⟩
      · simpa only [transition, if_pos regular] using status
      · intro r a c d si r8 r9 rsp
        exact (regs r a c d si r8 r9 rsp).trans (by cases r <;> first | contradiction | rfl)
      · exact ambient
    · simp [expectedTrace, flag]; omega
  · have suppressed : underused s ≠ 0 := flag
    let u := returned base s
    have last := one base (cleared base s) u 10 (by decide) e.gateLoaded live rfl rfl
      (execReturn base s e) (Fetched.done u)
    have finish := one base (branchFlag base s 8) (cleared base s) 8 (by decide) e.gateLoaded live
      rfl rfl (execClear base s live) last
    refine ⟨u, ?_, ?_, ?_, by simp [expectedTrace, flag]⟩
    · simpa only [expectedTrace, if_neg flag] using prepend (by rw [if_neg flag]; exact finish)
    · simp only [referenceMemory, if_neg flag]; rfl
    · refine ⟨rfl, rfl, by simp only [transition, if_neg suppressed]; rfl, ?_, live, rfl⟩
      intro r a c d si r8 r9 rsp
      cases r <;> first | contradiction | rfl

theorem quic_cc_acked.equal : Expected := by
  constructor <;> exact contract

#print axioms quic_cc_acked.equal

end Quic.CCAckedRFC.X86_64

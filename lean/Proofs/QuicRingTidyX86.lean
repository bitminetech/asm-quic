import Expected.QuicRingTidyX86Trace
import Proofs.QuicRingTidyReference
import Proofs.QuicRingTidyLinked

namespace Quic.RingTidy.X86_64

open X86

theorem decode_image : DecodeExpected := by unfold DecodeExpected; decide +kernel
theorem instruction_boundaries : OffsetsExpected := by unfold OffsetsExpected; decide +kernel

private theorem fetchAt {s : Cpu} {base : Val} (offset : Nat)
    (image : memoryImage base s.mem = byteImage)
    (pc : s.rip = base + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64) :
    fetch base s = decode (byteImage.drop offset) := by
  unfold fetch
  rw [image, pc, BitVec.add_comm base (BitVec.ofNat 64 offset), BitVec.add_sub_cancel]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

private theorem fetchedOne (base : Val) (s t : Cpu) (offset : Nat) (i : Instr)
    (loaded : memoryImage base s.mem = byteImage) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (runs : s.ms = none) (fits : offset < 2 ^ 64)
    (decodeEq : decode (byteImage.drop offset) = some i) (exec : step i s = t) :
    Fetched base [observe s i] s t :=
  .next runs ((fetchAt offset loaded pc fits).trans decodeEq) exec (.done _)

private theorem fetchedAppend {base : Val} {a b : List TraceEvent} {s t u : Cpu} :
    Fetched base a s t → Fetched base b t u → Fetched base (a ++ b) s u := by
  intro first second
  induction first with
  | done => exact second
  | next active decodeEq exec _ ih => exact .next active decodeEq exec (ih second)

set_option linter.unusedSimpArgs false

theorem enter_reads : EntryExpected := by
  intro base s pc running loaded
  let a : Cpu := {s with rip := base + 3, regs := {s.regs with r8 := capacity s}}
  let b : Cpu := {a with rip := base + 7, regs := {a.regs with rcx := initialHead s}}
  have ea : step encoding[0]!.2 s = a := by
    change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}), 3⟩ s = _
    simp [a, pc, capacity, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView,
      BitVec.and_allOnes]
  have eb : step encoding[1]!.2 a = b := by
    change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 8}), 4⟩ a = _
    simp [a, b, initialHead, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Size.mask, Value.writeView,
      BitVec.and_allOnes, BitVec.add_assoc]
  have ec : step encoding[2]!.2 b = enter s := by
    change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩ b = _
    simp [a, b, enter, pc, initialCount, step, Cpu.stopped, running, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Ea.addr, Ea.offset,
      Value.trunc, Size.mask, Value.writeView, BitVec.and_allOnes, BitVec.add_assoc]
  have fa := fetchedOne base s a 0 encoding[0]!.2 loaded (by simpa using pc) running (by decide) (by decide +kernel) ea
  have fb := fetchedOne base a b 3 encoding[1]!.2 loaded rfl running (by decide) (by decide +kernel) eb
  have fc := fetchedOne base b (enter s) 7 encoding[2]!.2 loaded rfl running (by decide) (by decide +kernel) ec
  have trace := fetchedAppend fa (fetchedAppend fb fc)
  simpa [observe, encoding, a, b, pc, Ea.addr, Ea.offset, Regs.get] using trace

private theorem writeN_frame (m : Mem) (base address value : Val) (n : Nat)
    (outside : ∀ i, i < n → address ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read address = m.read address := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have h0 : address ≠ base := by simpa using outside 0 (by omega)
    have hs : ∀ i, i < n → address ≠ (base + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have h := outside (i + 1) (by omega)
      have he : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [he] at h
      have hc : base + (BitVec.ofNat 64 i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        ac_rfl
      rwa [hc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

/-- The output store leaves every byte outside its eight-byte region unchanged. -/
private theorem writeOutput_frame (m : Mem) (output address value : Val)
    (outside : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.writeSize .q output value).read address = m.read address := by
  exact writeN_frame m output address value 8 outside

/-- A disjoint output cannot alter the return address on the stack. -/
private theorem output_preserves_return (m : Mem) (output stack value : Val)
    (disjoint : ∀ i j, i < 8 → j < 8 →
      stack + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    (m.writeSize .q output value).readSize .q stack = m.readSize .q stack := by
  apply Mem.readN_congr
  intro i hi
  exact writeOutput_frame m output _ value (fun j hj => disjoint i j hi hj)

private theorem storePreservesImage (m : Mem) (base pointer value : Val)
    (outside : ∀ i j, i < byteImage.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ pointer + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q pointer value) = memoryImage base m := by
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  rw [writeOutput_frame m pointer _ value (fun j hj => outside i j (List.mem_range.mp member) hj)]

theorem store_and_return : FinishExpected := by
  intro base s pc running loaded code stack target
  let first := s.mem.writeSize .q (s.regs.rdi + 8) s.regs.rcx
  let a : Cpu := { s with rip := base + 59, mem := first }
  let b : Cpu := { a with rip := base + 63, mem := finishMemory s }
  let c := step encoding[19]!.2 b
  let t := step encoding[20]!.2 c
  have ea : step encoding[17]!.2 s = a := by
    change step ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.reg .rcx), 4⟩ s = _
    simp [a, first, pc, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask, BitVec.and_allOnes, BitVec.add_assoc]
    rw [show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have eb : step encoding[18]!.2 a = b := by
    change step ⟨.mov .q (.mem {base := some .rdi, disp := 16}) (.reg .rdx), 4⟩ a = _
    simp [a, b, first, finishMemory, pc, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      Regs.get, Ea.addr, Ea.offset, Value.trunc, Size.mask, BitVec.and_allOnes, BitVec.add_assoc]
    rw [show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  have imageA : memoryImage base a.mem = byteImage := by
    change memoryImage base (s.mem.writeSize .q (s.regs.rdi + 8) s.regs.rcx) = byteImage
    rw [storePreservesImage]
    · exact loaded
    · intro i j hi hj
      exact (code i hi j hj).1
  have imageB : memoryImage base b.mem = byteImage := by
    rw [show b.mem = finishMemory s from rfl, finishMemory, storePreservesImage]
    · exact imageA
    · intro i j hi hj
      exact (code i hi j hj).2
  have stackEq : (finishMemory s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [finishMemory, output_preserves_return, output_preserves_return]
    · intro i j hi hj
      exact (stack i hi j hj).1
    · intro i j hi hj
      exact (stack i hi j hj).2
  have cleared : c.rip = base + 65#64 ∧
      c.regs = {s.regs with rax := 0} ∧ c.mem = finishMemory s ∧ c.ms = none ∧
      c.flags.df = s.flags.df ∧ c.xmm = s.xmm ∧ c.mxcsr = s.mxcsr ∧ c.mmx = s.mmx := by
    change let c := step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ b; _
    dsimp only
    simp [c, b, a, encoding, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Cpu.undefBit, Regs.get, Regs.set, Value.trunc, Value.writeView,
      Flags.logic, Flags.fromResult, BitVec.add_assoc]
  obtain ⟨cip, cregs, cmem, cms, cdf, cxmm, cmxcsr, cmmx⟩ := cleared
  have returns : t.rip = s.mem.readSize .q s.regs.rsp ∧ t.ms = none ∧ t.mem = finishMemory s ∧
      t.regs = {s.regs with rax := 0, rsp := s.regs.rsp + 8} ∧
      t.flags.df = s.flags.df ∧ t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx := by
    change let t := step ⟨.ret, 1⟩ c; _
    dsimp only
    simp [t, encoding, step, Cpu.stopped, Op.lockIllegal, Cpu.setReg, Cpu.readMem,
      Regs.get, Regs.set, Value.writeView, cms, cregs, cmem, stackEq, target, cdf, cxmm, cmxcsr, cmmx]
  have fa := fetchedOne base s a 55 encoding[17]!.2 loaded pc running (by decide) (by decide +kernel) ea
  have fb := fetchedOne base a b 59 encoding[18]!.2 imageA rfl running (by decide) (by decide +kernel) eb
  have fc := fetchedOne base b c 63 encoding[19]!.2 imageB rfl running (by decide) (by decide +kernel) rfl
  have fd := fetchedOne base c t 65 encoding[20]!.2 (cmem ▸ imageB) cip cms
    (by decide) (by decide +kernel) rfl
  have trace := fetchedAppend fa (fetchedAppend fb (fetchedAppend fc fd))
  refine ⟨t, ?_, returns⟩
  simpa [finishTrace, observe, encoding, a, b, pc, cip, cregs, Ea.addr, Ea.offset, Regs.get] using trace

theorem guard_count : GuardExpected := by
  intro base s pc running loaded destination
  let a := step encoding[3]!.2 s
  let t := step encoding[4]!.2 a
  have preserved : a.rip = base + 14#64 ∧ a.regs = s.regs ∧ a.mem = s.mem ∧ a.ms = none ∧
      a.flags.zf = (s.regs.rdx == 0#64) := by
    change let a := step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s; _
    dsimp only
    simp [a, encoding, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
      Regs.get, Value.trunc, Flags.logic, Flags.fromResult, Size.mask, pc, BitVec.add_assoc]
    rw [show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
    simp only [Value.isZero, Value.trunc, Size.mask]
    change ((s.regs.rdx &&& 18446744073709551615#64 &&& 18446744073709551615#64) == 0#64) = _
    simp only [show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes]
  obtain ⟨aPC, aRegs, aMem, aRuns, aZero⟩ := preserved
  have result : t.rip = (if s.regs.rdx = 0 then base + 55 else base + 16) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
    change let t := step ⟨.jcc .e 39, 2⟩ a; _
    dsimp only
    by_cases empty : s.regs.rdx = 0#64 <;>
      simp [t, encoding, step, Cpu.stopped, aRuns, Op.lockIllegal, Cpu.setRipChecked,
        Cpu.setRip, Cc.eval, aZero, aPC, aRegs, aMem, empty, show canonical (base + 55#64) = true from destination, BitVec.add_assoc]
  have fa := fetchedOne base s a 11 encoding[3]!.2 loaded pc running (by decide) (by decide +kernel) rfl
  have ft := fetchedOne base a t 14 encoding[4]!.2 (aMem ▸ loaded) aPC aRuns (by decide) (by decide +kernel) rfl
  exact ⟨t, by simpa [observe, encoding, pc, aPC] using fetchedAppend fa ft, result⟩

private theorem maskWord (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

set_option maxHeartbeats 1500000 in
theorem probe_record : ProbeExpected := by
  intro base s pc running loaded destination
  let a := step encoding[5]!.2 s
  let b := step encoding[6]!.2 a
  let c := step encoding[7]!.2 b
  let d := step encoding[8]!.2 c
  let e := step encoding[9]!.2 d
  let t := step encoding[10]!.2 e
  have A : a.rip = base + 19#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
      a.regs = {s.regs with rax := s.regs.rcx} := by
    change let a := step ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ s; _
    dsimp only
    simp [a, encoding, pc, step, Cpu.stopped, running, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView,
      BitVec.add_assoc, maskWord]
  obtain ⟨aPC, aMem, aRuns, aReg⟩ := A
  have B : b.rip = base + 23#64 ∧ b.mem = s.mem ∧ b.ms = none ∧
      b.regs = {s.regs with rax := s.regs.rcx <<< (7 : Nat)} := by
    change let b := step ⟨.shift .shl .q (.reg .rax) (.imm8 7), 4⟩ a; _
    dsimp only
    simp [b, encoding, aPC, aMem, aRuns, aReg, step, Cpu.stopped, running,
      Op.lockIllegal, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg,
      Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set, Flags.shiftCount,
      Value.trunc, Size.mask, Value.writeView, BitVec.add_assoc, maskWord]
  obtain ⟨bPC, bMem, bRuns, bReg⟩ := B
  have C : c.rip = base + 26#64 ∧ c.mem = s.mem ∧ c.ms = none ∧
      c.regs = {s.regs with rax := (s.regs.rcx <<< (7 : Nat)) + s.regs.rsi} := by
    change let c := step ⟨.bin .add .q (.reg .rax) (.reg .rsi), 3⟩ b; _
    dsimp only
    simp [c, encoding, bPC, bMem, bRuns, bReg, step, Cpu.stopped, running,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Regs.get, Regs.set,
      Value.trunc, Size.mask, Value.writeView, Flags.addResult, BitVec.add_assoc, maskWord]
  obtain ⟨cPC, cMem, cRuns, cReg⟩ := C
  have D : d.rip = base + 30#64 ∧ d.mem = s.mem ∧ d.ms = none ∧
      d.regs = {s.regs with rax := s.mem.readSize .q (infoAddress s)} := by
    change let d := step ⟨.mov .q (.reg .rax) (.mem {base := some .rax, disp := 16}), 4⟩ c; _
    dsimp only
    simp [d, encoding, cPC, cMem, cRuns, cReg, step, Cpu.stopped, running, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand,
      Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Size.mask, Value.writeView,
      Ea.addr, Ea.offset, infoAddress, BitVec.add_assoc, maskWord]
  obtain ⟨dPC, dMem, dRuns, dReg⟩ := D
  have E : e.rip = base + 36#64 ∧ e.mem = s.mem ∧ e.ms = none ∧ e.regs = d.regs ∧
      e.flags.zf = ((s.mem.readSize .q (infoAddress s) &&& 0x1000000#64) == 0#64) := by
    change let e := step ⟨.bin .test .q (.reg .rax) (.imm 0x1000000), 6⟩ d; _
    dsimp only
    simp [e, encoding, dPC, dMem, dRuns, dReg, step, Cpu.stopped, running, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags,
      Cpu.setRip, Regs.get, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc,
      Size.mask, BitVec.add_assoc, maskWord]
  obtain ⟨ePC, eMem, eRuns, eReg, eZero⟩ := E
  have T : t.rip = (if live s then base + 55 else base + 38) ∧
      t.regs = {s.regs with rax := s.mem.readSize .q (infoAddress s)} ∧
      t.mem = s.mem ∧ t.ms = none := by
    change let t := step ⟨.jcc .ne 17, 2⟩ e; _
    dsimp only
    have target : canonical (base + 55#64) = true := destination
    by_cases masked : s.mem.readSize .q (infoAddress s) &&& 0x1000000#64 = 0#64 <;>
      simp [t, encoding, step, Cpu.stopped, eRuns, Op.lockIllegal, Cpu.setRipChecked,
        Cpu.setRip, Cc.eval, eZero, ePC, eReg, dReg, eMem, masked, target, live, BitVec.add_assoc]
  have fa := fetchedOne base s a 16 encoding[5]!.2 loaded pc running (by decide) (by decide +kernel) rfl
  have fb := fetchedOne base a b 19 encoding[6]!.2 (aMem ▸ loaded) aPC aRuns (by decide) (by decide +kernel) rfl
  have fc := fetchedOne base b c 23 encoding[7]!.2 (bMem ▸ loaded) bPC bRuns (by decide) (by decide +kernel) rfl
  have fd := fetchedOne base c d 26 encoding[8]!.2 (cMem ▸ loaded) cPC cRuns (by decide) (by decide +kernel) rfl
  have fe := fetchedOne base d e 30 encoding[9]!.2 (dMem ▸ loaded) dPC dRuns (by decide) (by decide +kernel) rfl
  have ft := fetchedOne base e t 36 encoding[10]!.2 (eMem ▸ loaded) ePC eRuns (by decide) (by decide +kernel) rfl
  refine ⟨t, ?_, T⟩
  have trace := fetchedAppend fa (fetchedAppend fb (fetchedAppend fc (fetchedAppend fd (fetchedAppend fe ft))))
  simpa [probeTrace, observe, encoding, pc, aPC, bPC, cPC, dPC, ePC, cReg,
    Ea.addr, Ea.offset, Regs.get, infoAddress] using trace

set_option maxHeartbeats 1500000 in
theorem retire_one : RetireExpected := by
  intro base s pc running loaded destination
  let a := step encoding[11]!.2 s
  let b := step encoding[12]!.2 a
  let c := step encoding[13]!.2 b
  let d := step encoding[14]!.2 c
  let e := step encoding[15]!.2 d
  let t := step encoding[16]!.2 e
  let advance : Regs := {s.regs with rcx := s.regs.rcx + 1#64, rdx := s.regs.rdx - 1#64}
  have target : canonical (base + 11#64) = true := destination
  have A : a.rip = base + 42#64 ∧ a.mem = s.mem ∧ a.ms = none ∧
      a.regs = {s.regs with rdx := s.regs.rdx - 1#64} := by
    change let a := step ⟨.bin .sub .q (.reg .rdx) (.imm 1), 4⟩ s; _
    dsimp only
    simp [a, encoding, pc, step, Cpu.stopped, running, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Size.mask,
      Value.writeView, Flags.subResult, BitVec.add_assoc, maskWord]
  obtain ⟨aPC, aMem, aRuns, aReg⟩ := A
  have B : b.rip = base + 46#64 ∧ b.mem = s.mem ∧ b.ms = none ∧ b.regs = advance := by
    change let b := step ⟨.bin .add .q (.reg .rcx) (.imm 1), 4⟩ a; _
    dsimp only
    simp [b, encoding, aPC, aMem, aRuns, aReg, step, Cpu.stopped, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Size.mask,
      Value.writeView, Flags.addResult, BitVec.add_assoc, maskWord, advance]
  obtain ⟨bPC, bMem, bRuns, bReg⟩ := B
  have C : c.rip = base + 49#64 ∧ c.mem = s.mem ∧ c.ms = none ∧ c.regs = advance ∧
      c.flags.zf = ((s.regs.rcx + 1#64 - s.regs.r8) == 0#64) := by
    change let c := step ⟨.bin .cmp .q (.reg .rcx) (.reg .r8), 3⟩ b; _
    dsimp only
    simp [c, encoding, bPC, bMem, bRuns, bReg, step, Cpu.stopped, Op.lockIllegal,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc,
      Size.mask, BitVec.add_assoc, maskWord, advance]
  obtain ⟨cPC, cMem, cRuns, cReg, cZero⟩ := C
  have fa := fetchedOne base s a 38 encoding[11]!.2 loaded pc running (by decide) (by decide +kernel) rfl
  have fb := fetchedOne base a b 42 encoding[12]!.2 (aMem ▸ loaded) aPC aRuns (by decide) (by decide +kernel) rfl
  have fc := fetchedOne base b c 46 encoding[13]!.2 (bMem ▸ loaded) bPC bRuns (by decide) (by decide +kernel) rfl
  have fd := fetchedOne base c d 49 encoding[14]!.2 (cMem ▸ loaded) cPC cRuns (by decide) (by decide +kernel) rfl
  have first := fetchedAppend fa (fetchedAppend fb (fetchedAppend fc fd))
  by_cases wraps : s.regs.rcx + 1#64 = s.regs.r8
  · have D : d.rip = base + 51#64 ∧ d.mem = s.mem ∧ d.ms = none ∧ d.regs = advance := by
      change let d := step ⟨.jcc .ne (-40), 2⟩ c; _
      dsimp only
      simp [d, encoding, cPC, cMem, cRuns, cReg, cZero, wraps, step, Cpu.stopped,
        Op.lockIllegal, Cpu.setRip, Cc.eval, BitVec.add_assoc]
    obtain ⟨dPC, dMem, dRuns, dReg⟩ := D
    have E : e.rip = base + 53#64 ∧ e.mem = s.mem ∧ e.ms = none ∧
        e.regs = {s.regs with rcx := 0, rdx := s.regs.rdx - 1} := by
      change let e := step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ d; _
      dsimp only
      simp [e, encoding, dPC, dMem, dRuns, dReg, step, Cpu.stopped, Op.lockIllegal,
        wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.writeOperand,
        Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView,
        Flags.logic, Flags.fromResult, BitVec.add_assoc, advance]
    obtain ⟨ePC, eMem, eRuns, eReg⟩ := E
    have T : t.rip = base + 11 ∧ t.regs = {s.regs with rcx := wrappedHead s, rdx := s.regs.rdx - 1} ∧
        t.mem = s.mem ∧ t.ms = none := by
      change let t := step ⟨.jmp (.rel (-44)), 2⟩ e; _
      dsimp only
      simp [t, encoding, ePC, eMem, eRuns, eReg, step, Cpu.stopped, Op.lockIllegal,
        Cpu.setRipChecked, Cpu.setRip, BitVec.add_assoc, target, wrappedHead, wraps]
    have fe := fetchedOne base d e 51 encoding[15]!.2 (dMem ▸ loaded) dPC dRuns (by decide) (by decide +kernel) rfl
    have ft := fetchedOne base e t 53 encoding[16]!.2 (eMem ▸ loaded) ePC eRuns (by decide) (by decide +kernel) rfl
    refine ⟨t, ?_, T⟩
    simpa [retireTrace, wraps, observe, encoding, pc, aPC, bPC, cPC, dPC, ePC]
      using fetchedAppend first (fetchedAppend fe ft)
  · have diff : s.regs.rcx + 1#64 - s.regs.r8 ≠ 0#64 := by
      intro zero
      apply wraps
      have eq := congrArg (· + s.regs.r8) zero
      simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using eq
    have D : d.rip = base + 11 ∧ d.regs = {s.regs with rcx := wrappedHead s, rdx := s.regs.rdx - 1} ∧
        d.mem = s.mem ∧ d.ms = none := by
      change let d := step ⟨.jcc .ne (-40), 2⟩ c; _
      dsimp only
      simp [d, encoding, cPC, cMem, cRuns, cReg, cZero, diff, step, Cpu.stopped,
        Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, Cc.eval, BitVec.add_assoc,
        target, wrappedHead, wraps, advance]
    refine ⟨d, ?_, D⟩
    simpa [retireTrace, wraps, observe, encoding, pc, aPC, bPC, cPC] using first

private theorem headAddress (s : Cpu) : infoAddress s = slotAddress s s.regs.rcx.toNat := by
  simp [infoAddress, slotAddress, BitVec.ofNat_toNat]

private theorem oldestBit (s : Cpu) : slotLive s s.regs.rcx.toNat = true ↔ live s := by
  simp [slotLive, ← headAddress]

private theorem wrapNat (s : Cpu) (inside : s.regs.rcx.toNat < s.regs.r8.toNat) :
    (wrappedHead s).toNat = advanceHead s.regs.r8.toNat s.regs.rcx.toNat := by
  have inc : (s.regs.rcx + 1#64).toNat = s.regs.rcx.toNat + 1 := by
    have bound := s.regs.r8.isLt
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    change (s.regs.rcx.toNat + 1) % (2 ^ 64) = _
    exact Nat.mod_eq_of_lt (by omega)
  unfold wrappedHead advanceHead
  by_cases wraps : s.regs.rcx + 1#64 = s.regs.r8
  · have same := congrArg BitVec.toNat wraps
    rw [inc] at same
    simp only [if_pos wraps, if_pos same]
    rfl
  · have diff : s.regs.rcx.toNat + 1 ≠ s.regs.r8.toNat := by
      rw [← inc]
      exact fun equal => wraps (BitVec.eq_of_toNat_eq equal)
    simp only [if_neg wraps, if_neg diff, inc]

private theorem advanceInside {capacity head : Nat} (inside : head < capacity) :
    advanceHead capacity head < capacity := by
  unfold advanceHead
  split <;> omega

private theorem decreaseNat (n : Val) (nonzero : n ≠ 0) :
    (n - 1).toNat = n.toNat - 1 := by
  have positive : 0 < n.toNat :=
    Nat.pos_of_ne_zero (fun eq => nonzero (BitVec.eq_of_toNat_eq eq))
  have bound := n.isLt
  change (n - 1#64).toNat = _
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [show 2 ^ 64 - 1 + n.toNat = 2 ^ 64 + (n.toNat - 1) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 2200000 in
theorem scan_fetched : TraceLoopExpected := by
  intro base s
  generalize countEq : s.regs.rdx.toNat = count
  induction count generalizing s with
  | zero =>
    intro pc runs loaded loopPC exitPC headInside countInside
    have empty : s.regs.rdx = 0 := BitVec.eq_of_toNat_eq countEq
    obtain ⟨t, guard, ip, regs, mem, active⟩ := guard_count base s pc runs loaded exitPC
    rw [if_pos empty] at ip
    refine ⟨_, t, guard, ip, active, mem, ?_, ?_, ?_, by change 2 ≤ _; omega, rfl, rfl, rfl⟩
    · simp only [scanFrame, regs]
    · simp only [regs, scan]
    · simpa only [regs, scan] using countEq
  | succ n ih =>
    intro pc runs loaded loopPC exitPC headInside countInside
    have nonempty : s.regs.rdx ≠ 0 := by
      intro e
      rw [e] at countEq
      change 0 = n + 1 at countEq
      omega
    obtain ⟨a, guard, aPC, aRegs, aMem, aRuns⟩ := guard_count base s pc runs loaded exitPC
    rw [if_neg nonempty] at aPC
    obtain ⟨b, probed, bPC, bRegs, bMem, bRuns⟩ :=
      probe_record base a aPC aRuns (aMem ▸ loaded) exitPC
    have aInfo : infoAddress a = infoAddress s := by simp [infoAddress, aRegs]
    have bFrame : scanFrame b = scanFrame s := by simp only [scanFrame, bRegs, aRegs]
    have publicLive : live a ↔ live s := by simp [live, aInfo, aMem]
    have probeReads : (probeTrace base a).filterMap (·.2.2.1) = [(slotAddress s s.regs.rcx.toNat, 8)] := by
      simp only [probeTrace, aInfo, headAddress]
      rfl
    have fixedProbe : probeTrace base a = traceProbe base (slotAddress s s.regs.rcx.toNat) := by
      simp only [probeTrace, traceProbe, aInfo, headAddress]
    have probeLen : (probeTrace base a).length = 6 := by rfl
    by_cases oldest : live s
    · have liveA := publicLive.mpr oldest
      have refLive := (oldestBit s).mpr oldest
      rw [if_pos liveA] at bPC
      refine ⟨_, b, fetchedAppend guard probed, bPC, bRuns, bMem.trans aMem, bFrame,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [bRegs, aRegs, scan, refLive]
      · simpa [bRegs, aRegs, scan, refLive] using countEq
      · simp only [List.length_append, List.length_cons, List.length_nil, probeLen]
        omega
      · simp only [List.filterMap_append, List.filterMap_cons_none, List.filterMap_nil,
          List.nil_append, probeReads, scan, refLive, if_true, List.map_cons, List.map_nil]
      · rfl
      · simp only [scanTrace, refLive, if_true, List.append_nil, fixedProbe, traceGuard]
    · have deadA := fun h => oldest (publicLive.mp h)
      have refDead : slotLive s s.regs.rcx.toNat = false := by
        cases h : slotLive s s.regs.rcx.toNat
        · rfl
        · exact (oldest ((oldestBit s).mp h)).elim
      rw [if_neg deadA] at bPC
      have bRam := bMem.trans aMem
      obtain ⟨c, retired, cPC, cRegs, cMem, cRuns⟩ := retire_one base b bPC bRuns (bRam ▸ loaded) loopPC
      have cRam := cMem.trans bRam
      have cFrame : scanFrame c = scanFrame s := by simpa only [scanFrame, cRegs] using bFrame
      have cHead : c.regs.rcx.toNat = advanceHead s.regs.r8.toNat s.regs.rcx.toNat := by
        rw [cRegs]
        change (wrappedHead b).toNat = _
        rw [show wrappedHead b = wrappedHead s by simp [wrappedHead, bRegs, aRegs]]
        exact wrapNat s headInside
      have cCapacity : c.regs.r8 = s.regs.r8 := by rw [cRegs, bRegs, aRegs]
      have cCount : c.regs.rdx.toNat = n := by
        rw [cRegs, bRegs, aRegs]
        change (s.regs.rdx - 1).toNat = n
        rw [decreaseNat _ nonempty, countEq]
        omega
      have cInside : c.regs.rcx.toNat < c.regs.r8.toNat := by
        rw [cHead, cCapacity]
        exact advanceInside headInside
      have cAddress (i : Nat) : slotAddress c i = slotAddress s i := by simp [slotAddress, cRegs, bRegs, aRegs]
      have cLive : slotLive c = slotLive s := by
        funext i
        simp only [slotLive, cAddress, cRam]
      have cCountInside : c.regs.rdx.toNat ≤ c.regs.r8.toNat := by
        rw [cCapacity, cCount]
        omega
      obtain ⟨es, t, loop, ip, active, mem, frame, head, count, bound, reads, writes, matchesPublic⟩ :=
        ih c cCount cPC cRuns (cRam ▸ loaded) loopPC exitPC cInside (cCount ▸ cCountInside)
      have headInc : (s.regs.rcx + 1#64).toNat = s.regs.rcx.toNat + 1 := by
        have fits := s.regs.r8.isLt
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      have retiresWithin : (retireTrace base b).length + wrapAllowance c ≤ 5 + wrapAllowance s := by
        unfold retireTrace
        rw [bRegs, aRegs]
        by_cases wraps : s.regs.rcx + 1#64 = s.regs.r8
        · have endOfRing := congrArg BitVec.toNat wraps
          rw [headInc] at endOfRing
          have cZero : c.regs.rcx.toNat = 0 := by simp [cHead, advanceHead, endOfRing]
          have noSecondWrap : ¬ c.regs.r8.toNat ≤ c.regs.rcx.toNat + c.regs.rdx.toNat := by
            rw [cCapacity, cZero, cCount]
            omega
          have firstWrap : s.regs.r8.toNat ≤ s.regs.rcx.toNat + s.regs.rdx.toNat := by omega
          simp [wraps, wrapAllowance, noSecondWrap, firstWrap]
        · have belowEnd : s.regs.rcx.toNat + 1 ≠ s.regs.r8.toNat :=
            fun same => wraps (BitVec.eq_of_toNat_eq (headInc.trans same))
          have cNext : c.regs.rcx.toNat = s.regs.rcx.toNat + 1 := by
            simp [cHead, advanceHead, belowEnd]
          have sameAllowance : wrapAllowance c = wrapAllowance s := by
            unfold wrapAllowance
            rw [cNext, cCapacity, cCount, show s.regs.rcx.toNat + 1 + n =
              s.regs.rcx.toNat + s.regs.rdx.toNat by omega]
          simp [wraps, sameAllowance]
      have retirePublic : retireTrace base b =
          traceRetire base (s.regs.rcx.toNat + 1 = s.regs.r8.toNat) := by
        unfold retireTrace traceRetire
        rw [bRegs, aRegs]
        have equivalent : s.regs.rcx + 1#64 = s.regs.r8 ↔
            s.regs.rcx.toNat + 1 = s.regs.r8.toNat := by
          constructor
          · intro equal
            exact headInc.symm.trans (congrArg BitVec.toNat equal)
          · intro equal
            exact BitVec.eq_of_toNat_eq (headInc.trans equal)
        simp only [equivalent]
      have retireEvents :
          (retireTrace base b).filterMap (·.2.2.1) = [] ∧
          (retireTrace base b).filterMap (·.2.2.2) = [] := by
        unfold retireTrace
        split <;> exact ⟨rfl, rfl⟩
      refine ⟨_, t, fetchedAppend guard (fetchedAppend probed (fetchedAppend retired loop)), ip, active,
        mem.trans cRam, frame.trans cFrame, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [head]
        simp only [scan, refDead, Bool.false_eq_true, if_false, cHead, cCapacity, cLive]
      · rw [count]
        simp only [scan, refDead, Bool.false_eq_true, if_false, cHead, cCapacity, cLive]
      · simp only [List.length_append, List.length_cons, List.length_nil, probeLen]
        omega
      · simp only [List.filterMap_append, List.filterMap_cons_none, List.filterMap_nil, List.nil_append,
          probeReads, retireEvents.1, reads, scan, refDead, Bool.false_eq_true, if_false, List.map_cons,
          cHead, cCapacity, cLive, cAddress, List.cons_append, List.nil_append]
      · simp only [List.filterMap_append, List.filterMap_cons_none, List.filterMap_nil,
          List.nil_append, retireEvents.2, writes]
        rfl
      · rw [fixedProbe, retirePublic, matchesPublic, cHead, cCapacity, cLive]
        have addressEq : slotAddress c = slotAddress s := funext cAddress
        rw [addressEq]
        simp only [scanTrace, refDead, Bool.false_eq_true, if_false, traceGuard]

set_option maxHeartbeats 1500000 in
theorem trace_execution : TraceExecutionExpected := by
  intro base s h
  let a := enter s
  have entryPath := enter_reads base s h.entry h.running h.image
  have aPC : a.rip = base + 11 := congrArg (· + 11) h.entry
  have aAddress (i : Nat) : slotAddress a i = slotAddress s i := rfl
  have aLive : slotLive a = slotLive s := rfl
  obtain ⟨es, b, loop, bPC, bRuns, bMem, bFrame, bHead, bCount, bBound, bRead, bWrite, bTrace⟩ :=
    scan_fetched base a aPC h.running h.image h.loopPC h.exitPC h.headInside h.countInside
  have bDI : b.regs.rdi = s.regs.rdi := by
    change (scanFrame b).rdi = (scanFrame a).rdi
    exact congrArg Regs.rdi bFrame
  have bSP : b.regs.rsp = s.regs.rsp := by
    change (scanFrame b).rsp = (scanFrame a).rsp
    exact congrArg Regs.rsp bFrame
  have bFrameABI : abiFrame b = abiFrame s := by
    let nonvolatile (regs : Regs) := (regs.rbx, regs.rbp, regs.r12, regs.r13, regs.r14, regs.r15)
    change nonvolatile (scanFrame b) = nonvolatile (scanFrame a)
    exact congrArg nonvolatile bFrame
  have bRam : b.mem = s.mem := bMem
  have bCode : ∀ i, i < byteImage.length → OutsideStores b (base + BitVec.ofNat 64 i) := by
    intro i hi
    simpa only [OutsideStores, bDI] using h.codeSeparated i hi
  have bStack : ∀ i, i < 8 → OutsideStores b (b.regs.rsp + BitVec.ofNat 64 i) := by
    intro i hi
    simpa only [OutsideStores, bSP, bDI] using h.stackSeparated i hi
  have bTarget : canonical (b.mem.readSize .q b.regs.rsp) = true := by
    rw [bRam, bSP]
    exact h.returnPC
  obtain ⟨t, exitPath, exitIP, exitRuns, exitMem, exitRegs, _, _, _, _⟩ :=
    store_and_return base b bPC bRuns (bRam ▸ h.image) bCode bStack bTarget
  obtain ⟨headRef, countRef, _, _, _, _, _⟩ := scan_matches_reference
    (slotLive s) (capacity s).toNat (initialHead s).toNat (initialCount s).toNat h.headInside
  have head : b.regs.rcx = referenceHead s := by
    change b.regs.rcx.toNat =
      (scan (slotLive s) (capacity s).toNat (initialHead s).toNat (initialCount s).toNat).1 at bHead
    simp only [referenceHead, ← headRef, ← bHead, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have count : b.regs.rdx = referenceCount s := by
    change b.regs.rdx.toNat =
      (scan (slotLive s) (capacity s).toNat (initialHead s).toNat (initialCount s).toNat).2.1 at bCount
    simp only [referenceCount, ← countRef, ← bCount, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let pre : List TraceEvent := [(base, 3, some (s.regs.rdi, 8), none),
    (base + 3, 4, some (s.regs.rdi + 8, 8), none), (base + 7, 4, some (s.regs.rdi + 16, 8), none)]
  refine ⟨pre ++ (es ++ finishTrace base b), t, fetchedAppend entryPath (fetchedAppend loop exitPath),
    ?_, ?_, exitRuns, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [bRam, bSP] using exitIP
  · rw [exitRegs]
  · rw [exitMem, finishMemory, bRam, bDI, head, count]
    rfl
  · rw [exitRegs, bSP]
  · unfold abiFrame at *
    rw [exitRegs]
    exact bFrameABI
  · simp only [pre, finishTrace, List.length_append, List.length_cons, List.length_nil]
    have allowance : wrapAllowance a ≤ 1 := by unfold wrapAllowance; split <;> decide
    change es.length ≤ 13 * (initialCount s).toNat + 7 + wrapAllowance a at bBound
    omega
  · rw [List.filterMap_append, List.filterMap_append, bRead]
    change List.filterMap (·.2.2.1) pre ++
      ((scan (slotLive s) (capacity s).toNat (initialHead s).toNat (initialCount s).toNat).2.2.map
        (fun i => (slotAddress s i, 8)) ++ (finishTrace base b).filterMap (·.2.2.1)) = _
    simp only [pre, finishTrace, readTrace, bSP, List.filterMap_cons_none, List.filterMap_cons_some,
      List.filterMap_nil, List.append_assoc]
    rfl
  · rw [List.filterMap_append, List.filterMap_append, bWrite]
    simp only [pre, finishTrace, bDI, List.filterMap_cons_none, List.filterMap_cons_some,
      List.filterMap_nil, List.nil_append]
    rfl

  · have addr : slotAddress a = slotAddress s := funext aAddress
    have out : finishTrace base b = finishTrace base s := by simp only [finishTrace, bDI, bSP]
    simp only [publicTrace, pre, bTrace, addr, aLive, out]
    rfl

theorem tight_execution : TightExecutionExpected := by
  intro base s entry
  obtain ⟨es, t, path, ip, status, running, mem, sp, abi, bound, reads, writes, _⟩ :=
    trace_execution base s entry
  exact ⟨es, t, path, ip, status, running, mem, sp, abi, bound, reads, writes⟩

private theorem scanTrace_public (base : Val) (addr : Nat → Val)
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
  intro base s t leftEntry rightEntry equalPublic
  obtain ⟨metadataEq, ring, stack, target, cap, head, count, liveEq⟩ := equalPublic
  have addr : slotAddress s = slotAddress t := by
    funext i
    simp only [slotAddress, ring]
  have scan := scanTrace_public base (slotAddress s) (slotLive s) (slotLive t) (capacity s).toNat
    (initialHead s).toNat (initialCount s).toNat leftEntry.headInside liveEq
  have same : publicTrace base s = publicTrace base t := by
    simp only [publicTrace, finishTrace, metadataEq, stack, ← cap, ← head, ← count, ← addr, scan]
  obtain ⟨es, left, lpath, lip, _, _, _, _, _, _, _, _, lpub⟩ := trace_execution base s leftEntry
  obtain ⟨fs, right, rpath, rip, _, _, _, _, _, _, _, _, rpub⟩ := trace_execution base t rightEntry
  exact ⟨es, left, right, lpath, (lpub.trans (same.trans rpub.symm)).symm ▸ rpath,
    lip, rip, lip.trans (target.trans rip.symm)⟩

theorem execution : ExecutionExpected := by
  intro base s entry
  obtain ⟨es, t, fetched, ip, status, running, memory, sp, frame, bound, reads, writes⟩ :=
    tight_execution base s entry
  exact ⟨es, t, fetched, ip, status, running, memory, sp, frame, by omega, reads, writes⟩

private theorem tightLinkedExecution (p : Quic.Put24.Contract.Profile) : TightLinkedExecutionExpected p := by
  intro load site s linked entry _
  exact ⟨Linked.loaded_target p load site s.mem.read linked, tight_execution load.actualEntry s entry⟩

theorem linux_tight_execution : TightLinkedExecutionExpected .linuxX86 := tightLinkedExecution .linuxX86
theorem macos_tight_execution : TightLinkedExecutionExpected .macosX86 := tightLinkedExecution .macosX86
theorem windows_tight_execution : TightLinkedExecutionExpected .windowsX86 := tightLinkedExecution .windowsX86

private theorem linkedExecution (p : Quic.Put24.Contract.Profile) : LinkedExecutionExpected p := by
  intro load site s linked entry _
  exact ⟨Linked.loaded_target p load site s.mem.read linked, execution load.actualEntry s entry⟩

theorem linux_execution : LinkedExecutionExpected .linuxX86 := linkedExecution .linuxX86
theorem macos_execution : LinkedExecutionExpected .macosX86 := linkedExecution .macosX86
theorem windows_execution : LinkedExecutionExpected .windowsX86 := linkedExecution .windowsX86

end Quic.RingTidy.X86_64

import Expected.QuicHandleX86
import Proofs.QuicHandleContract
import Proofs.QuicHandleArithmetic
import Proofs.QuicRd8X86_64

namespace Quic.Handle.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1048576
set_option maxHeartbeats 7000000

private def loadSlot : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
private def saveSlot : Instr := ⟨.mov .q (.reg .r9) (.reg .rax), 3⟩
private def subtractTable : Instr := ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
private def addBase : Instr := ⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩
private def loadGeneration : Instr := ⟨.mov .d (.reg .r9) (.mem {base := some .r9}), 3⟩
private def compareStride : Instr := ⟨.bin .cmp .q (.mem {base := some .rdx}) (.imm 352), 7⟩
private def branchStream : Instr := ⟨.jcc .e 9, 2⟩
private def scale (factor : Val) : Instr := ⟨.imulr .q .rax (.reg .rax) (some factor), 7⟩
private def jump : Instr := ⟨.jmp (.rel 7), 2⟩
private def shrink : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 28), 4⟩
private def moveHigh : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩
private def unite : Instr := ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩
private def storeOutput : Instr := ⟨.mov .q (.mem {base := some .r8}) (.reg .rax), 3⟩

private theorem fetchedAt {base : Val} {s t u : Cpu} {events : List TraceEvent} {i : Instr}
    {event : TraceEvent} (n : Nat) (bounded : n < 57) (loaded : memoryImage base s.mem = image .linuxX86)
    (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 n)
    (decoded : decode ((image .linuxX86).drop n) = some i) (seen : observe s i = event)
    (next : step i s = t) (tail : Fetched base t events u) : Fetched base s (event :: events) u := by
  rw [← seen]
  apply Fetched.next running
  · unfold fetch
    rw [loaded, pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)] using decoded
  · rw [next]
    exact tail

private theorem stableImage {base output value : Val} {m : Mem}
    (loaded : memoryImage base m = image .linuxX86)
    (apart : ∀ i j, i < 57 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q output value) = image .linuxX86 := by
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (writeOutput_frame m output _ value (fun j hj => apart i j (List.mem_range.mp hi) hj))

private theorem wordByte (m : Mem) (p w : Val) (i : Nat) (hi : i < 8) :
    (m.writeSize .q p w).read (p + BitVec.ofNat 64 i) = (w >>> (8 * i)).setWidth 8 := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Mem.writeSize, Mem.writeN, Mem.write, Mem.read, BitVec.add_assoc, ← BitVec.shiftRight_add]

private theorem unique {base : Val} {s a b : Cpu} {left right : List TraceEvent}
    (ha : Fetched base s left a) (hb : Fetched base s right b)
    (len : left.length = right.length) : a = b ∧ left = right := by
  induction ha generalizing right b with
  | done => cases hb <;> simp_all
  | next _ instruction _ ih =>
    cases hb with
    | done => simp at len
    | next _ other remaining =>
      cases Option.some.inj (instruction.symm.trans other)
      obtain ⟨rfl, rfl⟩ := ih remaining (Nat.succ.inj len)
      exact ⟨rfl, rfl⟩

private def scaled (factor : Val) (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let overflow := Value.imulOverflow .q s.regs.rax factor
  {s₄ with
    regs := {s.regs with rax := s.regs.rax * factor}
    flags := Flags.mulFlags overflow sf zf af pf s.flags
    rip := s.rip + 7}

private theorem signed_qword (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

private theorem scale_low (word factor : Val) : (Value.imulPair .q word factor).1 = word * factor := by
  unfold Value.imulPair
  rw [signed_qword, signed_qword]
  let product := word.toInt * factor.toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * factor
  have nonnegative := Int.emod_nonneg product (by decide : (2 : Int) ^ 128 ≠ 0)
  have reduced := congrArg Int.toNat (Int.emod_emod_of_dvd product
    (by decide : (2 : Int) ^ 64 ∣ (2 : Int) ^ 128))
  rw [Int.toNat_emod (hx := nonnegative) (hy := (by decide : 0 ≤ (2 : Int) ^ 64))] at reduced
  change (product % 2 ^ 128).toNat % 2 ^ 64 = (product % 2 ^ 64).toNat at reduced
  rw [reduced]
  have bound : (product % 2 ^ 64).toNat < 2 ^ 64 := by
    have positive : 0 < (2 : Int) ^ 64 := by decide
    have smaller := Int.emod_lt_of_pos product positive
    omega
  have word_eq : BitVec.ofNat 64 (product % 2 ^ 64).toNat = BitVec.ofInt 64 product := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofInt, Nat.mod_eq_of_lt bound]
    exact Int.emod_lt_of_pos _ (by decide)
  rw [word_eq]
  rw [show product = word.toInt * factor.toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem scale_effect (factor : Val) (s : Cpu) (live : s.ms = none) :
    step (scale factor) s = scaled factor s := by
  simp [scale, scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
      show (Size.q != Size.b) = true by decide]
  rw [show s.regs.rax &&& 18446744073709551615#64 = s.regs.rax by exact BitVec.and_allOnes]
  rw [show factor &&& 18446744073709551615#64 = factor by exact BitVec.and_allOnes, scale_low]
  exact ⟨rfl, rfl⟩

private def shiftLow (s : Cpu) : Cpu :=
  let result := s.regs.rax >>> (28 : Nat)
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  {s with
    regs := {s.regs with rax := result}
    flags := Flags.shiftFlags .shr .q s.regs.rax result 28 cf ofl af s.flags
    rip := s.rip + 4}

private def shiftHigh (s : Cpu) : Cpu :=
  let result := s.regs.r9 <<< (32 : Nat)
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  {s with
    regs := {s.regs with r9 := result}
    flags := Flags.shiftFlags .shl .q s.regs.r9 result 32 cf ofl af s.flags
    rip := s.rip + 4}

private def combine (s : Cpu) : Cpu :=
  let result := s.regs.rax ||| s.regs.r9
  let (af, s) := s.undefBit
  {s with
    regs := {s.regs with rax := result}
    rip := s.rip + 3
    flags := Flags.logic .q result af s.flags}

private theorem shift_low (s : Cpu) (live : s.ms = none) : step shrink s = shiftLow s := by
  simp [shrink, shiftLow, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount, allOnes]

private theorem shift_high (s : Cpu) (live : s.ms = none) : step moveHigh s = shiftHigh s := by
  simp [moveHigh, shiftHigh, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount, allOnes]

private theorem combine_effect (s : Cpu) (live : s.ms = none) : step unite s = combine s := by
  simp [unite, combine, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem subZero (a b : BitVec 64) : a - b = 0#64 ↔ a = b := by
  constructor
  · intro z
    have h := congrArg (fun v : BitVec 64 => v + b) z
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using h
  · intro eq
    rw [eq, BitVec.sub_self]

private theorem compareZF (a : Val) (f : Flags) :
    (Flags.sub .q a 352 f).zf = (a == 352) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    allOnes]
  exact subZero a 352

private theorem truncateGeneration (word : Val) :
    (word.setWidth 32).zeroExtend 64 = Value.trunc .d word := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc, Size.mask, BitVec.toNat_setWidth, BitVec.toNat_and]
  have bound : word.toNat % 2^32 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt bound]
  exact (Nat.and_two_pow_sub_one_eq_mod word.toNat 32).symm

private theorem connectionPath (os : OS) (load : Load os.profile) (s : Cpu)
    (e : Entry os load s) (path : ((input s).stride == 352) = false) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  let a := (input s).slot
  let b := (input s).table
  let d := (input s).stride
  let g := (input s).generation.zeroExtend 64
  let s1 := {s with regs := {s.regs with rax := a}, rip := s.rip + 3}
  let s2 := {s1 with regs := {s1.regs with r9 := a}, rip := s1.rip + 3}
  let s3 := {s2 with regs := {s2.regs with rax := a - b}, flags := Flags.sub .q a b s2.flags, rip := s2.rip + 3}
  let s4 := {s3 with regs := {s3.regs with r9 := generationPtr s}, flags := Flags.add .q a s.regs.rdi s3.flags, rip := s3.rip + 3}
  let s5 := {s4 with regs := {s4.regs with r9 := g}, rip := s4.rip + 3}
  let s6 := {s5 with flags := Flags.sub .q d 352 s5.flags, rip := s5.rip + 7}
  let s7 := {s6 with rip := s6.rip + 2}
  let s8 := scaled 106523 s7
  let s9 := {s8 with rip := s8.rip + 9}
  let s10 := shiftLow s9
  let s11 := shiftHigh s10
  let s12 := combine s11
  let s13 := {s12 with mem := s.mem.writeSize .q s.regs.r8 (input s).word, rip := s12.rip + 3}
  let s14 := cleared s13
  let t := {s14 with regs := {s14.regs with rsp := s.regs.rsp + 8}, rip := load.actualCall + 5}
  have hs : d ≠ 352 := by
    change (d == 352) = false at path
    intro same
    rw [same] at path
    contradiction
  have hf : multiplier (input s).stride = 106523 := by
    change multiplier d = _
    exact if_neg hs
  have wordEq : (((a - b) * 106523) >>> (28 : Nat)) ||| (g <<< (32 : Nat)) = (input s).word := by
    obtain ⟨layout, _⟩ := e.layout
    rw [← hf]
    exact arithmetic layout (input s).generation
  have h0 : step loadSlot s = s1 := by
    simp [loadSlot, s1, a, input, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h3 : step saveSlot s1 = s2 := by
    simp [saveSlot, s1, s2, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h6 : step subtractTable s2 = s3 := by
    simp [subtractTable, s1, s2, s3, b, input, Flags.subResult, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h9 : step addBase s3 = s4 := by
    simp [addBase, s1, s2, s3, s4, a, input, generationPtr, Flags.addResult, BitVec.add_comm, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h12 : step loadGeneration s4 = s5 := by
    simp [loadGeneration, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, generationPtr, g, input, truncateGeneration]
  have h15 : step compareStride s5 = s6 := by
    simp [compareStride, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, d, input, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h22 : step branchStream s6 = s7 := by
    have z : s6.flags.zf = false := (compareZF d s5.flags).trans path
    have canonicalTarget : canonical (s6.rip + 11) = true := by
      simpa [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc] using e.codeCanonical 33 (by decide)
    simp [branchStream, step, Cpu.stopped, show s6.ms = none from e.running, Op.lockIllegal, Cc.eval, z, Cpu.setRipChecked, Cpu.setRip, s7, BitVec.add_assoc, canonicalTarget]
  have h24 : step (scale 106523) s7 = s8 := by
    exact scale_effect 106523 s7 e.running
  have h31 : step jump s8 = s9 := by
    have canonicalTarget : canonical (s8.rip + 9) = true := by
      simpa [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc] using e.codeCanonical 40 (by decide)
    simp [jump, step, Cpu.stopped, show s8.ms = none from e.running, Op.lockIllegal, Cpu.setRipChecked, Cpu.setRip, s9, BitVec.add_assoc, canonicalTarget]
    intro fault
    cases canonicalTarget.symm.trans fault
  have h40 : step shrink s9 = s10 := by
    exact shift_low s9 e.running
  have h44 : step moveHigh s10 = s11 := by
    exact shift_high s10 e.running
  have h48 : step unite s11 = s12 := by
    exact combine_effect s11 e.running
  have h51 : step storeOutput s12 = s13 := by
    simp [storeOutput, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
    exact congrArg (s.mem.writeSize .q s.regs.r8) wordEq
  have h54 : step Quic.Rd8.X86_64.clearStatus s13 = s14 := by
    exact clearRax s13 e.running
  have h56 : step Quic.Rd8.X86_64.returnInstruction s14 = t := by
    have stack := output_preserves_return s.mem s.regs.r8 s.regs.rsp (input s).word e.outputStack
    have canon : canonical (s14.mem.readSize .q s14.regs.rsp) = true := by
      change canonical ((s.mem.writeSize .q s.regs.r8 (input s).word).readSize .q s.regs.rsp) = true
      rw [stack]
      exact e.canonicalReturn
    rw [ret s14 e.running canon]
    change ({s14 with
      regs := {s14.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.r8 (input s).word).readSize .q s.regs.rsp} : Cpu) = t
    rw [stack, e.link]
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(load.actualEntry, some (s.regs.rcx,8), none),
       (load.actualEntry + 3, none, none),
       (load.actualEntry + 6, some (s.regs.rsi,8), none),
       (load.actualEntry + 9, none, none),
       (load.actualEntry + 12, some (generationPtr s,4), none),
       (load.actualEntry + 15, some (s.regs.rdx,8), none),
       (load.actualEntry + 22, none, none),
       (load.actualEntry + 24, none, none),
       (load.actualEntry + 31, none, none),
       (load.actualEntry + 40, none, none),
       (load.actualEntry + 44, none, none),
       (load.actualEntry + 48, none, none),
       (load.actualEntry + 51, none, some (s.regs.r8,8)),
       (load.actualEntry + 54, none, none),
       (load.actualEntry + 56, some (s.regs.rsp,8), none)] := by
    cases os <;> simp only [Registered.trace, registered, OS.profile, instructionSites, path] <;> simp
  have loaded : memoryImage load.actualEntry s.mem = image .linuxX86 := by cases os <;> exact e.code
  have imageOut := stableImage loaded e.outputCode (value := (input s).word)
  refine ⟨t, ⟨by change _ = (if (input s).stride == 352 then 14 else 15); rw [traceEq, path]; rfl, ?_⟩, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt 0 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h0 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, loadSlot, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 3 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h3 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, saveSlot, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 6 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h6 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, subtractTable, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 9 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h9 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, addBase, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 12 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h12 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, loadGeneration, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 15 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h15 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, compareStride, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 22 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h22 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, branchStream, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 24 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h24 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, scale, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 31 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h31 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, jump, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 40 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h40 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, shrink, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 44 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h44 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, moveHigh, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 48 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h48 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, unite, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 51 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h51 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, storeOutput, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 54 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h54 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.clearStatus, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 56 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h56 (.done _)
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.returnInstruction, Ea.addr, Ea.offset, Regs.get]
  · simp only [Machine.Output, registered]
    refine ⟨rfl, ?_, ?_⟩
    · intro addr apart
      exact writeOutput_frame s.mem s.regs.r8 addr (input s).word apart
    · intro i hi
      exact congrArg some (wordByte s.mem s.regs.r8 (input s).word i hi)
  · exact ⟨rfl, rfl, e.running, rfl, rfl⟩

structure ReplayEntry (os : OS) (load : Load os.profile) (s : Cpu) where
  readable : Val → Prop
  writable : Val → Prop
  executable : Val → Prop
  running : s.ms = none
  code : memoryImage load.actualEntry s.mem = image os.profile
  pc : s.rip = load.actualEntry
  layout : StateLayout (input s) s.regs.rdi s.regs.rsi s.regs.r8
  link : s.mem.readSize .q s.regs.rsp = load.actualCall + 5
  canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true
  tableAligned : s.regs.rsi.toNat % 8 = 0
  strideAligned : s.regs.rdx.toNat % 8 = 0
  slotAligned : s.regs.rcx.toNat % 8 = 0
  generationAligned : (generationPtr s).toNat % 8 = 0
  outputAligned : s.regs.r8.toNat % 8 = 0
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  tableExtent : (Region.mk s.regs.rsi 8).Valid
  strideExtent : (Region.mk s.regs.rdx 8).Valid
  slotExtent : (Region.mk s.regs.rcx 8).Valid
  generationExtent : (Region.mk (generationPtr s) 4).Valid
  outputExtent : (Region.mk s.regs.r8 8).Valid
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  codeExtent : (Region.mk load.actualEntry 57).Valid
  codeCanonical : ∀ i, i < 57 → canonical (load.actualEntry + BitVec.ofNat 64 i) = true
  tableReadable : ∀ i, i < 8 → readable (s.regs.rsi + BitVec.ofNat 64 i)
  strideReadable : ∀ i, i < 8 → readable (s.regs.rdx + BitVec.ofNat 64 i)
  slotReadable : ∀ i, i < 8 → readable (s.regs.rcx + BitVec.ofNat 64 i)
  generationReadable : ∀ i, i < 4 → readable (generationPtr s + BitVec.ofNat 64 i)
  outputWritable : ∀ i, i < 8 → writable (s.regs.r8 + BitVec.ofNat 64 i)
  stackReadable : ∀ i, i < 8 → readable (s.regs.rsp + BitVec.ofNat 64 i)
  codeExecutable : ∀ i, i < 57 → executable (load.actualEntry + BitVec.ofNat 64 i)
  outputTable : (Region.mk s.regs.r8 8).Disjoint ⟨s.regs.rsi, 8⟩
  outputStride : (Region.mk s.regs.r8 8).Disjoint ⟨s.regs.rdx, 8⟩
  outputSlot : (Region.mk s.regs.r8 8).Disjoint ⟨s.regs.rcx, 8⟩
  outputStack : ∀ i j, i < 8 → j < 8 →
    s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 57 → j < 8 →
    load.actualEntry + BitVec.ofNat 64 i ≠ s.regs.r8 + BitVec.ofNat 64 j

theorem replayStream (os : OS) (load : Load os.profile) (s : Cpu)
    (e : ReplayEntry os load s) (path : ((input s).stride == 352) = true) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧
      (registered os).status t = some 0 := by
  let a := (input s).slot
  let b := (input s).table
  let d := (input s).stride
  let g := (input s).generation.zeroExtend 64
  let s1 := {s with regs := {s.regs with rax := a}, rip := s.rip + 3}
  let s2 := {s1 with regs := {s1.regs with r9 := a}, rip := s1.rip + 3}
  let s3 := {s2 with regs := {s2.regs with rax := a - b}, flags := Flags.sub .q a b s2.flags, rip := s2.rip + 3}
  let s4 := {s3 with regs := {s3.regs with r9 := generationPtr s}, flags := Flags.add .q a s.regs.rdi s3.flags, rip := s3.rip + 3}
  let s5 := {s4 with regs := {s4.regs with r9 := g}, rip := s4.rip + 3}
  let s6 := {s5 with flags := Flags.sub .q d 352 s5.flags, rip := s5.rip + 7}
  let s7 := {s6 with rip := s6.rip + 11}
  let s8 := scaled 762601 s7
  let s9 := shiftLow s8
  let s10 := shiftHigh s9
  let s11 := combine s10
  let s12 := {s11 with mem := s.mem.writeSize .q s.regs.r8 (input s).word, rip := s11.rip + 3}
  let s13 := cleared s12
  let t := {s13 with regs := {s13.regs with rsp := s.regs.rsp + 8}, rip := load.actualCall + 5}
  have hs : d = 352 := beq_iff_eq.mp path
  have hf : multiplier (input s).stride = 762601 := by
    change multiplier d = _
    exact if_pos hs
  have wordEq : (((a - b) * 762601) >>> (28 : Nat)) ||| (g <<< (32 : Nat)) = (input s).word := by
    obtain ⟨layout, _⟩ := e.layout
    rw [← hf]
    exact arithmetic layout (input s).generation
  have h0 : step loadSlot s = s1 := by
    simp [loadSlot, s1, a, input, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h3 : step saveSlot s1 = s2 := by
    simp [saveSlot, s1, s2, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h6 : step subtractTable s2 = s3 := by
    simp [subtractTable, s1, s2, s3, b, input, Flags.subResult, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h9 : step addBase s3 = s4 := by
    simp [addBase, s1, s2, s3, s4, a, input, generationPtr, Flags.addResult, BitVec.add_comm, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h12 : step loadGeneration s4 = s5 := by
    simp [loadGeneration, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, generationPtr, g, input, truncateGeneration]
  have h15 : step compareStride s5 = s6 := by
    simp [compareStride, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, d, input, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  have h22 : step branchStream s6 = s7 := by
    have z : s6.flags.zf = true := (compareZF d s5.flags).trans path
    have canonicalTarget : canonical (s6.rip + 11) = true := by
      simpa [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc] using e.codeCanonical 33 (by decide)
    simp [branchStream, step, Cpu.stopped, show s6.ms = none from e.running, Op.lockIllegal, Cc.eval, z, Cpu.setRipChecked, Cpu.setRip, s7, BitVec.add_assoc, canonicalTarget]
    intro fault
    cases canonicalTarget.symm.trans fault
  have h33 : step (scale 762601) s7 = s8 := by
    exact scale_effect 762601 s7 e.running
  have h40 : step shrink s8 = s9 := by
    exact shift_low s8 e.running
  have h44 : step moveHigh s9 = s10 := by
    exact shift_high s9 e.running
  have h48 : step unite s10 = s11 := by
    exact combine_effect s10 e.running
  have h51 : step storeOutput s11 = s12 := by
    simp [storeOutput, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
    exact congrArg (s.mem.writeSize .q s.regs.r8) wordEq
  have h54 : step Quic.Rd8.X86_64.clearStatus s12 = s13 := by
    exact clearRax s12 e.running
  have h56 : step Quic.Rd8.X86_64.returnInstruction s13 = t := by
    have stack := output_preserves_return s.mem s.regs.r8 s.regs.rsp (input s).word e.outputStack
    have canon : canonical (s13.mem.readSize .q s13.regs.rsp) = true := by
      change canonical ((s.mem.writeSize .q s.regs.r8 (input s).word).readSize .q s.regs.rsp) = true
      rw [stack]
      exact e.canonicalReturn
    rw [ret s13 e.running canon]
    change ({s13 with
      regs := {s13.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.r8 (input s).word).readSize .q s.regs.rsp} : Cpu) = t
    rw [stack, e.link]
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(load.actualEntry, some (s.regs.rcx,8), none),
       (load.actualEntry + 3, none, none),
       (load.actualEntry + 6, some (s.regs.rsi,8), none),
       (load.actualEntry + 9, none, none),
       (load.actualEntry + 12, some (generationPtr s,4), none),
       (load.actualEntry + 15, some (s.regs.rdx,8), none),
       (load.actualEntry + 22, none, none),
       (load.actualEntry + 33, none, none),
       (load.actualEntry + 40, none, none),
       (load.actualEntry + 44, none, none),
       (load.actualEntry + 48, none, none),
       (load.actualEntry + 51, none, some (s.regs.r8,8)),
       (load.actualEntry + 54, none, none),
       (load.actualEntry + 56, some (s.regs.rsp,8), none)] := by
    cases os <;> simp only [Registered.trace, registered, OS.profile, instructionSites, path] <;> simp
  have loaded : memoryImage load.actualEntry s.mem = image .linuxX86 := by cases os <;> exact e.code
  have imageOut := stableImage loaded e.outputCode (value := (input s).word)
  refine ⟨t, ⟨by change _ = (if (input s).stride == 352 then 14 else 15); rw [traceEq, path]; rfl, ?_⟩, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt 0 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h0 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, loadSlot, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 3 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h3 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, saveSlot, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 6 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h6 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, subtractTable, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 9 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h9 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, addBase, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 12 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h12 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, loadGeneration, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 15 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h15 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, compareStride, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 22 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h22 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, branchStream, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 33 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h33 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, scale, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 40 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h40 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, shrink, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 44 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h44 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, moveHigh, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 48 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h48 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, unite, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 51 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h51 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, storeOutput, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 54 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h54 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.clearStatus, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 56 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h56 (.done _)
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.returnInstruction, Ea.addr, Ea.offset, Regs.get]
  · simp only [Machine.Output, registered]
    refine ⟨rfl, ?_, ?_⟩
    · intro addr apart
      exact writeOutput_frame s.mem s.regs.r8 addr (input s).word apart
    · intro i hi
      exact congrArg some (wordByte s.mem s.regs.r8 (input s).word i hi)
  · exact ⟨rfl, rfl, e.running, rfl, rfl⟩


private theorem replay (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  cases h : ((input s).stride == 352)
  · exact connectionPath os load s e h
  · exact replayStream os load s ⟨e.readable, e.writable, e.executable, e.running,
      e.code, e.pc, e.layout, e.link,
      e.canonicalReturn, e.tableAligned, e.strideAligned, e.slotAligned,
      e.generationAligned, e.outputAligned, e.stackAligned, e.directionClear,
      e.tableExtent, e.strideExtent, e.slotExtent, e.generationExtent,
      e.outputExtent, e.stackExtent, e.codeExtent, e.codeCanonical,
      e.tableReadable, e.strideReadable, e.slotReadable, e.generationReadable,
      e.outputWritable, e.stackReadable, e.codeExecutable, e.outputTable,
      e.outputStride, e.outputSlot, e.outputStack, e.outputCode⟩ h

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_fetched
  · intro load s ⟨entry⟩
    exact replay os load s entry
  · intro load s left right a b h₁ h₂
    exact (unique h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)).1
  · intro load s events t ⟨entry⟩ actual
    obtain ⟨u, expected, _⟩ := replay os load s entry
    exact (unique actual.2 expected.2 (actual.1.trans expected.1.symm)).2
  · intro load s ⟨entry⟩
    apply Registered.footprint_from_extents
    cases os <;> exact entry.codeExtent

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.Handle.X86_64

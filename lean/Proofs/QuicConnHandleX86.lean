import Expected.QuicConnHandleX86
import Proofs.QuicConnHandleContract
import Proofs.QuicRd8X86_64

namespace Quic.ConnHandle.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 1048576
set_option maxHeartbeats 7000000

private def loadSlot : Instr := ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
private def subtractBase : Instr := ⟨.bin .sub .q (.reg .rax) (.reg .rdi), 3⟩
private def subtractTable : Instr :=
  ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi, disp := 912}), 7⟩
private def loadGeneration : Instr := ⟨.mov .d (.reg .r9) (.mem {base := some .rsi}), 3⟩
private def scale (factor : Val) : Instr := ⟨.imulr .q .rax (.reg .rax) (some factor), 7⟩
private def shrink : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 28), 4⟩
private def moveHigh : Instr := ⟨.shift .shl .q (.reg .r9) (.imm8 32), 4⟩
private def unite : Instr := ⟨.bin .or .q (.reg .rax) (.reg .r9), 3⟩
private def storeOutput : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩

private theorem fetchedAt {base : Val} {s t u : Cpu} {events : List TraceEvent} {i : Instr}
    {event : TraceEvent} (n : Nat) (bounded : n < 40) (loaded : memoryImage base s.mem = image .linuxX86)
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
    (apart : ∀ i j, i < 40 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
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

private theorem truncateGeneration (word : Val) :
    (word.setWidth 32).zeroExtend 64 = Value.trunc .d word := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc, Size.mask, BitVec.toNat_setWidth, BitVec.toNat_and]
  have bound : word.toNat % 2^32 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt bound]
  exact (Nat.and_two_pow_sub_one_eq_mod word.toNat 32).symm

private theorem replay (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let a := (input s).slot
  let b := (input s).table
  let g := (input s).generation.zeroExtend 64
  let s1 := {s with regs := {s.regs with rax := generationPtr s}, rip := s.rip + 3}
  let s2 := {s1 with
    regs := {s1.regs with rax := a}
    flags := Flags.sub .q (generationPtr s) s.regs.rdi s1.flags, rip := s1.rip + 3}
  let s3 := {s2 with
    regs := {s2.regs with rax := a - b}
    flags := Flags.sub .q a b s2.flags, rip := s2.rip + 7}
  let s4 := {s3 with regs := {s3.regs with r9 := g}, rip := s3.rip + 3}
  let s5 := scaled 106523 s4
  let s6 := shiftLow s5
  let s7 := shiftHigh s6
  let s8 := combine s7
  let s9 := {s8 with mem := s.mem.writeSize .q s.regs.rdx (input s).word, rip := s8.rip + 3}
  let s10 := cleared s9
  let t := {s10 with regs := {s10.regs with rsp := s.regs.rsp + 8}, rip := load.actualCall + 5}
  have wordEq : (((a - b) * 106523) >>> (28 : Nat)) ||| (g <<< (32 : Nat)) = (input s).word := by
    obtain ⟨layout, _⟩ := e.layout
    exact packed (input s) layout
  have h0 : step loadSlot s = s1 := by
    simp [loadSlot, s1, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, step, Cpu.stopped,
      e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand,
      Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc,
      Value.writeView, Size.mask, allOnes, a, b, g, input, tablePtr, generationPtr, truncateGeneration, Flags.subResult]
  have h1 : step subtractBase s1 = s2 := by
    simp [subtractBase, s1, s2, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, step,
      Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, allOnes, a, b, g, input, tablePtr, generationPtr, truncateGeneration,
      Flags.subResult]
  have h2 : step subtractTable s2 = s3 := by
    simp [subtractTable, s1, s2, s3, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, step,
      Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, allOnes, a, b, g, input, tablePtr, generationPtr, truncateGeneration,
      Flags.subResult]
  have h3 : step loadGeneration s3 = s4 := by
    simp [loadGeneration, s1, s2, s3, s4, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc,
      step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.getReg,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, allOnes, a, b, g, input, tablePtr, generationPtr, truncateGeneration,
      Flags.subResult]
  have h4 : step (scale 106523) s4 = s5 := by
    exact scale_effect 106523 s4 e.running
  have h5 : step shrink s5 = s6 := by
    exact shift_low s5 e.running
  have h6 : step moveHigh s6 = s7 := by
    exact shift_high s6 e.running
  have h7 : step unite s7 = s8 := by
    exact combine_effect s7 e.running
  have h8 : step storeOutput s8 = s9 := by
    simp [storeOutput, s1, s2, s3, s4, s5, s6, s7, s8, s9, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit,
      BitVec.add_assoc, step, Cpu.stopped, e.running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
    exact congrArg (s.mem.writeSize .q s.regs.rdx) wordEq
  have h9 : step Quic.Rd8.X86_64.clearStatus s9 = s10 := by
    exact clearRax s9 e.running
  have h10 : step Quic.Rd8.X86_64.returnInstruction s10 = t := by
    have stack := output_preserves_return s.mem s.regs.rdx s.regs.rsp (input s).word e.outputStack
    have canon : canonical (s10.mem.readSize .q s10.regs.rsp) = true := by
      change canonical ((s.mem.writeSize .q s.regs.rdx (input s).word).readSize .q s.regs.rsp) = true
      rw [stack]
      exact e.canonicalReturn
    rw [ret s10 e.running canon]
    change ({s10 with
      regs := {s10.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.rdx (input s).word).readSize .q s.regs.rsp} : Cpu) = t
    rw [stack, e.link]
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(load.actualEntry, none, none),
       (load.actualEntry + 3, none, none),
       (load.actualEntry + 6, some (tablePtr s,8), none),
       (load.actualEntry + 13, some (generationPtr s,4), none),
       (load.actualEntry + 16, none, none),
       (load.actualEntry + 23, none, none),
       (load.actualEntry + 27, none, none),
       (load.actualEntry + 31, none, none),
       (load.actualEntry + 34, none, some (s.regs.rdx,8)),
       (load.actualEntry + 37, none, none),
       (load.actualEntry + 39, some (s.regs.rsp,8), none)] := by
    cases os <;> simp [Registered.trace, registered, OS.profile, widths, generationPtr]
  have loaded : memoryImage load.actualEntry s.mem = image .linuxX86 := by
    cases os <;> exact e.code
  have imageOut := stableImage loaded e.outputCode (value := (input s).word)
  refine ⟨t, ⟨by rw [traceEq]; rfl, ?_⟩, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt 0 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h0 ?_
    · simp [e.pc, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, loadSlot, Ea.addr,
      Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 3 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h1 ?_
    · simp [e.pc, s1, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe, subtractBase,
      Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 6 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h2 ?_
    · simp [e.pc, s1, s2, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe,
      subtractTable, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 13 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h3 ?_
    · simp [e.pc, s1, s2, s3, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe,
      loadGeneration, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 16 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h4 ?_
    · simp [e.pc, s1, s2, s3, s4, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc, observe,
      scale, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 23 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h5 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc,
      observe, shrink, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 27 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h6 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc,
      observe, moveHigh, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 31 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h7 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc,
      observe, unite, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 34 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h8 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit,
      BitVec.add_assoc, observe, storeOutput, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 37 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h9 ?_
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit,
      BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit,
      BitVec.add_assoc, observe, Quic.Rd8.X86_64.clearStatus, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
    refine fetchedAt 39 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h10 (.done _)
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit,
      BitVec.add_assoc]
    · simp [e.pc, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, scaled, shiftLow, shiftHigh, combine, cleared, Cpu.undefBit,
      BitVec.add_assoc, observe, Quic.Rd8.X86_64.returnInstruction, Ea.addr, Ea.offset, Regs.get, tablePtr, generationPtr]
  · simp only [Machine.Output, registered]
    refine ⟨rfl, ?_, ?_⟩
    · intro addr apart
      exact writeOutput_frame s.mem s.regs.rdx addr (input s).word apart
    · intro i hi
      exact congrArg some (wordByte s.mem s.regs.rdx (input s).word i hi)
  · exact ⟨rfl, rfl, e.running, rfl, rfl⟩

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

end Quic.ConnHandle.X86_64

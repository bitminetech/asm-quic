import Expected.QuicStreamIndexX86
import Proofs.QuicStreamIndexContract
import Proofs.QuicRd8X86_64

namespace Quic.StreamIndex.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 7000000

private def loadInput : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
private def scale : Instr := ⟨.imulr .q .rax (.reg .rax) (some 762601), 7⟩
private def subtractTable : Instr := ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rdi}), 3⟩
private def shrink : Instr := ⟨.shift .shr .q (.reg .rax) (.imm8 28), 4⟩
private def storeOutput : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .rax), 3⟩

inductive Recorded (base : Val) : Cpu → List TraceEvent → Cpu → Prop where
  | done (s : Cpu) : Recorded base s [] s
  | next {s t : Cpu} {events : List TraceEvent} {i : Instr} (n : Nat)
      (site : n ∈ (fetchSites .linuxX86).map Prod.fst)
      (pc : s.rip = base + BitVec.ofNat 64 n)
      (decoded : decode ((image .linuxX86).drop n) = some i)
      (running : s.ms = none) (fetch : fetch base s = some i)
      (tail : Recorded base (step i s) events t) :
      Recorded base s (observe s i :: events) t

theorem Recorded.forget {base : Val} {s t : Cpu} {events : List TraceEvent}
    (run : Recorded base s events t) : Fetched base s events t := by
  induction run with
  | done => exact .done _
  | next _ _ _ _ live fetch _ ih => exact .next live fetch ih

private theorem fetchedAt {base : Val} {s t u : Cpu} {events : List TraceEvent} {i : Instr}
    {event : TraceEvent} (n : Nat) (site : n ∈ (fetchSites .linuxX86).map Prod.fst)
    (bounded : n < 23) (loaded : memoryImage base s.mem = image .linuxX86)
    (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 n)
    (decoded : decode ((image .linuxX86).drop n) = some i) (seen : observe s i = event)
    (next : step i s = t) (tail : Recorded base t events u) : Recorded base s (event :: events) u := by
  rw [← seen]
  apply Recorded.next n site pc decoded running
  · unfold fetch
    rw [loaded, pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)] using decoded
  · rw [next]
    exact tail

private theorem stableImage {base output value : Val} {m : Mem}
    (loaded : memoryImage base m = image .linuxX86)
    (apart : ∀ i j, i < 23 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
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

private def scaled (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let overflow := Value.imulOverflow .q s.regs.rax 762601
  {s₄ with
    regs := {s.regs with rax := s.regs.rax * 762601}
    flags := Flags.mulFlags overflow sf zf af pf s.flags
    rip := s.rip + 7}

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    step loadInput s = {s with regs := {s.regs with rax := (input s).index}, rip := s.rip + 3} := by
  simp [loadInput, input, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem signed_qword (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

private theorem scale_low (word : Val) : (Value.imulPair .q word 762601#64).1 = word * 762601#64 := by
  unfold Value.imulPair
  rw [signed_qword, signed_qword]
  let product := word.toInt * (762601 : Val).toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * 762601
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
  rw [show product = word.toInt * (762601 : Val).toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem scale_effect (s : Cpu) (live : s.ms = none) :
    step scale s = scaled s := by
  simp [scale, scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
      show (Size.q != Size.b) = true by decide]
  rw [show s.regs.rax &&& 18446744073709551615#64 = s.regs.rax by exact BitVec.and_allOnes]
  rw [scale_low]
  exact ⟨rfl, rfl⟩

private theorem subtract_effect (s : Cpu) (live : s.ms = none) :
    step subtractTable s = {s with
      regs := {s.regs with rax := s.regs.rax - (input s).table}
      flags := Flags.sub .q s.regs.rax (input s).table s.flags
      rip := s.rip + 3} := by
  simp [subtractTable, input, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.subResult]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step storeOutput s = {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax, rip := s.rip + 3} := by
  simp [storeOutput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

private def shiftState (s : Cpu) : Cpu :=
  let result := s.regs.rax >>> 28
  let (cf, s) := s.undefBit
  let (ofl, s) := s.undefBit
  let (af, s) := s.undefBit
  {s with
    regs := {s.regs with rax := result}
    flags := Flags.shiftFlags .shr .q s.regs.rax result 28 cf ofl af s.flags
    rip := s.rip + 4}

private theorem shift_effect (s : Cpu) (live : s.ms = none) :
    step shrink s = shiftState s := by
  simp [shrink, shiftState, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.shiftCount, allOnes]

private theorem shiftDF (a b : Val) (c o af : Bool) (f : Flags) :
    (Flags.shiftFlags .shr .q a b 28 c o af f).df = f.df := rfl

theorem replayAt (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, Recorded load.actualEntry s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let index := (input s).index
  let table := (input s).table
  generalize hword : (input s).word = value
  let s1 := {s with regs := {s.regs with rax := index}, rip := s.rip + 3}
  let s2 := {s1 with
    regs := {s1.regs with rax := index - table}
    flags := Flags.sub .q index table s1.flags
    rip := s1.rip + 3}
  let s3 := scaled s2
  let s4 := shiftState s3
  let s5 := {s4 with mem := s.mem.writeSize .q s.regs.rdx value, rip := s4.rip + 3}
  let s6 := cleared s5
  let t := {s6 with regs := {s6.regs with rsp := s.regs.rsp + 8}, rip := load.actualCall + 5}
  obtain ⟨layout, _⟩ := e.layout
  have computed : ((index - table) * 762601) >>> (28 : Nat) = value := (arithmetic layout).trans hword
  have h0 : step loadInput s = s1 := load_effect s e.running
  have h1 : step subtractTable s1 = s2 := subtract_effect s1 e.running
  have h2 : step scale s2 = s3 := scale_effect s2 e.running
  have h3 : step shrink s3 = s4 := shift_effect s3 e.running
  have h4 : step storeOutput s4 = s5 := by
    rw [store_effect s4 e.running]
    change ({s4 with mem := s.mem.writeSize .q s.regs.rdx (((index - table) * 762601) >>> (28 : Nat)), rip := s4.rip + 3} : Cpu) = s5
    rw [computed]
  have h5 : step Quic.Rd8.X86_64.clearStatus s5 = s6 := clearRax s5 e.running
  have stack := output_preserves_return s.mem s.regs.rdx s.regs.rsp value e.outputStack
  have canon : canonical (s6.mem.readSize .q s6.regs.rsp) = true := by
    change canonical ((s.mem.writeSize .q s.regs.rdx value).readSize .q s.regs.rsp) = true
    rw [stack]
    exact e.canonicalReturn
  have h6 : step Quic.Rd8.X86_64.returnInstruction s6 = t := by
    rw [ret s6 e.running canon]
    change ({s6 with
      regs := {s6.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.rdx value).readSize .q s.regs.rsp} : Cpu) = t
    rw [stack, e.link]
  have loaded : memoryImage base s.mem = image .linuxX86 := by cases os <;> exact e.code
  have imageOut := stableImage loaded e.outputCode (value := value)
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(base, some (s.regs.rsi,8), none), (base + 3, some (s.regs.rdi,8), none),
       (base + 6, none, none), (base + 13, none, none), (base + 17, none, some (s.regs.rdx,8)),
       (base + 20, none, none), (base + 22, some (s.regs.rsp,8), none)] := by
    cases os <;> simp [Registered.trace, registered, OS.profile, base]
  refine ⟨t, ?_, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt 0 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h0 ?_
    · simp [base, e.pc, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc, observe, loadInput, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 3 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h1 ?_
    · simp [base, e.pc, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc, observe, subtractTable, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 6 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h2 ?_
    · simp [base, e.pc, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc, observe, scale, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 13 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h3 ?_
    · simp [base, e.pc, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc, observe, shrink, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 17 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h4 ?_
    · simp [base, e.pc, s4, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s4, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc, observe, storeOutput, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 20 (by decide) (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h5 ?_
    · simp [base, e.pc, s5, s4, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s5, s4, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.clearStatus, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 22 (by decide) (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h6 (.done _)
    · simp [base, e.pc, s6, s5, s4, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s6, s5, s4, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.returnInstruction, Ea.addr, Ea.offset, Regs.get]
  · simp only [Machine.Output, registered, hword]
    refine ⟨rfl, ?_, ?_⟩
    · intro a apart
      exact writeOutput_frame s.mem s.regs.rdx a value apart
    · intro i hi
      exact congrArg some (wordByte s.mem s.regs.rdx value i hi)
  · simp [registered, t, s6, s5, s4, s3, s2, s1, scaled, shiftState, cleared, Cpu.undefBit,
      e.running, nonvolatile, ambient, Flags.logic, Flags.sub, shiftDF, Flags.fromResult]
    rfl

private theorem replay (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  obtain ⟨t,run,post⟩ := replayAt os load s e
  exact ⟨t,⟨by cases os <;> rfl,run.forget⟩,post⟩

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

end Quic.StreamIndex.X86_64

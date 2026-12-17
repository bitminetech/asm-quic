import Expected.QuicStreamAtX86
import Proofs.QuicStreamAtContract
import Proofs.QuicRd8X86_64

namespace Quic.StreamAt.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000

private def loadInput : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩
private def fiveTimes : Instr := ⟨.lea .q .rcx {base := some .rax, index := some .rax, scale := .s4}, 4⟩
private def elevenTimes : Instr := ⟨.lea .q .rax {base := some .rax, index := some .rcx, scale := .s2}, 4⟩
private def shift : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩
private def addBase : Instr := ⟨.bin .add .q (.reg .rax) (.mem {base := some .rdi}), 3⟩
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
    (bounded : n < 24) (loaded : memoryImage base s.mem = image .linuxX86)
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
    (apart : ∀ i j, i < 24 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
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

private def shifted (s : Cpu) : Cpu :=
  let (cf, s₁) := s.undefBit
  let (of, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let value := s.regs.rax <<< (5 : Nat)
  {s₃ with
    regs := {s.regs with rax := value}
    flags := Flags.shiftFlags .shl .q s.regs.rax value 5 cf of af s.flags
    rip := s.rip + 4}

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    step loadInput s = {s with regs := {s.regs with rax := (input s).index}, rip := s.rip + 3} := by
  simp [loadInput, input, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem five_effect (s : Cpu) (live : s.ms = none) :
    step fiveTimes s = {s with
      regs := {s.regs with rcx := s.regs.rax + (s.regs.rax <<< (2 : Nat))}
      rip := s.rip + 4} := by
  simp [fiveTimes, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Regs.set, Value.writeView, Scale.toVal, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft] <;> rfl

private theorem eleven_effect (s : Cpu) (live : s.ms = none) :
    step elevenTimes s = {s with
      regs := {s.regs with rax := s.regs.rax + (s.regs.rcx <<< (1 : Nat))}
      rip := s.rip + 4} := by
  simp [elevenTimes, step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
    Ea.offset, Regs.get, Regs.set, Value.writeView, Scale.toVal, BitVec.shiftLeft_eq_mul_twoPow, -BitVec.mul_twoPow_eq_shiftLeft] <;> rfl

private theorem shift_effect (s : Cpu) (live : s.ms = none) :
    step shift s = shifted s := by
  simp [shift, shifted, step, Cpu.stopped, live, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem add_effect (s : Cpu) (live : s.ms = none) :
    step addBase s = {s with
      regs := {s.regs with rax := s.regs.rax + (input s).table}
      flags := Flags.add .q s.regs.rax (input s).table s.flags
      rip := s.rip + 3} := by
  simp [addBase, input, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step storeOutput s = {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax, rip := s.rip + 3} := by
  simp [storeOutput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

theorem replayAt (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, Recorded load.actualEntry s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let index := (input s).index
  let table := (input s).table
  let value := (input s).word
  let five := index + (index <<< (2 : Nat))
  let eleven := index + (five <<< (1 : Nat))
  let s1 := {s with regs := {s.regs with rax := index}, rip := s.rip + 3}
  let s2 := {s1 with regs := {s1.regs with rcx := five}, rip := s1.rip + 4}
  let s3 := {s2 with regs := {s2.regs with rax := eleven}, rip := s2.rip + 4}
  let s4 := shifted s3
  let s5 := {s4 with
    regs := {s4.regs with rax := value}
    flags := Flags.add .q s4.regs.rax table s4.flags
    rip := s4.rip + 3}
  let s6 := {s5 with mem := s.mem.writeSize .q s.regs.rdx value, rip := s5.rip + 3}
  let s7 := cleared s6
  let t := {s7 with regs := {s7.regs with rsp := s.regs.rsp + 8}, rip := load.actualCall + 5}
  have h0 : step loadInput s = s1 := load_effect s e.running
  have h1 : step fiveTimes s1 = s2 := five_effect s1 e.running
  have h2 : step elevenTimes s2 = s3 := eleven_effect s2 e.running
  have h3 : step shift s3 = s4 := shift_effect s3 e.running
  have h4 : step addBase s4 = s5 := by
    rw [add_effect s4 e.running]
    change ({s4 with
      regs := {s4.regs with rax := (eleven <<< (5 : Nat)) + table}
      flags := Flags.add .q s4.regs.rax table s4.flags
      rip := s4.rip + 3} : Cpu) = s5
    rw [show (eleven <<< (5 : Nat)) = index * 352 from scaled index, arithmetic (input s)]
  have h5 : step storeOutput s5 = s6 := store_effect s5 e.running
  have h6 : step Quic.Rd8.X86_64.clearStatus s6 = s7 := clearRax s6 e.running
  have stack := output_preserves_return s.mem s.regs.rdx s.regs.rsp value e.outputStack
  have canon : canonical (s7.mem.readSize .q s7.regs.rsp) = true := by
    change canonical ((s.mem.writeSize .q s.regs.rdx value).readSize .q s.regs.rsp) = true
    rw [stack]
    exact e.canonicalReturn
  have h7 : step Quic.Rd8.X86_64.returnInstruction s7 = t := by
    rw [ret s7 e.running canon]
    change ({s7 with
      regs := {s7.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.rdx value).readSize .q s.regs.rsp} : Cpu) = t
    rw [stack, e.link]
  have loaded : memoryImage base s.mem = image .linuxX86 := by cases os <;> exact e.code
  have imageOut := stableImage loaded e.outputCode (value := value)
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(base, some (s.regs.rsi,8), none), (base + 3, none, none), (base + 7, none, none),
       (base + 11, none, none), (base + 15, some (s.regs.rdi,8), none),
       (base + 18, none, some (s.regs.rdx,8)), (base + 21, none, none),
       (base + 23, some (s.regs.rsp,8), none)] := by
    cases os <;> simp [Registered.trace, registered, OS.profile, base]
  refine ⟨t, ?_, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt 0 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h0 ?_
    · simp [base, e.pc, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, loadInput, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 3 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h1 ?_
    · simp [base, e.pc, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, fiveTimes, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 7 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h2 ?_
    · simp [base, e.pc, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, elevenTimes, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 11 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h3 ?_
    · simp [base, e.pc, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, shift, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 15 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h4 ?_
    · simp [base, e.pc, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, addBase, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 18 (by decide) (by decide) loaded e.running ?_ (by decide +kernel) ?_ h5 ?_
    · simp [base, e.pc, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, storeOutput, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 21 (by decide) (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h6 ?_
    · simp [base, e.pc, s6, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s6, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.clearStatus, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 23 (by decide) (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h7 (.done _)
    · simp [base, e.pc, s7, s6, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s7, s6, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.returnInstruction, Ea.addr, Ea.offset, Regs.get]
  · refine ⟨rfl, ?_, ?_⟩
    · intro a apart
      exact writeOutput_frame s.mem s.regs.rdx a value apart
    · intro i hi
      exact congrArg some (wordByte s.mem s.regs.rdx value i hi)
  · simp [registered, t, s7, s6, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit,
      e.running, nonvolatile, ambient, Flags.logic, Flags.add, Flags.fromResult]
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

end Quic.StreamAt.X86_64

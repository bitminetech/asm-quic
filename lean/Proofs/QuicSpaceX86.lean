import Expected.QuicSpaceX86
import Proofs.QuicSpaceContract
import Proofs.QuicRd8X86_64

namespace Quic.Space.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000

private def loadInput : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩
private def scale : Instr := ⟨.imulr .q .rax (.reg .rax) (some 496), 7⟩
private def addBase : Instr := ⟨.bin .add .q (.reg .rax) (.imm 344), 6⟩
private def storeOutput : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩

private theorem fetchedAt {base : Val} {s t u : Cpu} {events : List TraceEvent} {i : Instr}
    {event : TraceEvent} (n : Nat) (bounded : n < 22) (loaded : memoryImage base s.mem = image .linuxX86)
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
    (apart : ∀ i j, i < 22 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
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
  let overflow := Value.imulOverflow .q s.regs.rax 496
  {s₄ with
    regs := {s.regs with rax := s.regs.rax * 496}
    flags := Flags.mulFlags overflow sf zf af pf s.flags
    rip := s.rip + 7}

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    step loadInput s = {s with regs := {s.regs with rax := input s}, rip := s.rip + 3} := by
  simp [loadInput, input, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem scale_effect (s : Cpu) (live : s.ms = none) (valid : validIndex s.regs.rax) :
    step scale s = scaled s := by
  rcases valid_values _ valid with q | q | q <;>
    simp [scale, scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Value.imulPair, q,
      show (Size.q != Size.b) = true by decide] <;> rfl

private theorem add_effect (s : Cpu) (live : s.ms = none) :
    step addBase s = {s with
      regs := {s.regs with rax := s.regs.rax + 344}
      flags := Flags.add .q s.regs.rax 344 s.flags
      rip := s.rip + 6} := by
  simp [addBase, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step storeOutput s = {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax, rip := s.rip + 3} := by
  simp [storeOutput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

private theorem replay (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let value := Registered.result (input s)
  let s1 := {s with regs := {s.regs with rax := input s}, rip := s.rip + 3}
  let s2 := scaled s1
  let s3 := {s2 with
    regs := {s2.regs with rax := value}
    flags := Flags.add .q s2.regs.rax 344 s2.flags
    rip := s2.rip + 6}
  let s4 := {s3 with mem := s.mem.writeSize .q s.regs.rsi value, rip := s3.rip + 3}
  let s5 := cleared s4
  let t := {s5 with regs := {s5.regs with rsp := s.regs.rsp + 8}, rip := load.actualCall + 5}
  have h0 : step loadInput s = s1 := load_effect s e.running
  have h1 : step scale s1 = s2 := scale_effect s1 e.running e.index
  have h2 : step addBase s2 = s3 := by
    rw [add_effect s2 e.running]
    change ({s2 with
      regs := {s2.regs with rax := input s * 496 + 344}
      flags := Flags.add .q s2.regs.rax 344 s2.flags
      rip := s2.rip + 6} : Cpu) = s3
    rw [arithmetic _ e.index]
  have h3 : step storeOutput s3 = s4 := store_effect s3 e.running
  have h4 : step Quic.Rd8.X86_64.clearStatus s4 = s5 := clearRax s4 e.running
  have stack := output_preserves_return s.mem s.regs.rsi s.regs.rsp value e.outputStack
  have canon : canonical (s5.mem.readSize .q s5.regs.rsp) = true := by
    change canonical ((s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp) = true
    rw [stack]
    exact e.canonicalReturn
  have h5 : step Quic.Rd8.X86_64.returnInstruction s5 = t := by
    rw [ret s5 e.running canon]
    change ({s5 with
      regs := {s5.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp} : Cpu) = t
    rw [stack, e.link]
  have loaded : memoryImage base s.mem = image .linuxX86 := by cases os <;> exact e.code
  have imageOut := stableImage loaded e.outputCode (value := value)
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(base, some (s.regs.rdi,8), none), (base + 3, none, none), (base + 10, none, none),
       (base + 16, none, some (s.regs.rsi,8)), (base + 19, none, none),
       (base + 21, some (s.regs.rsp,8), none)] := by
    cases os <;> simp [Registered.trace, registered, OS.profile, base]
  refine ⟨t, ⟨by rw [traceEq]; rfl, ?_⟩, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt 0 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h0 ?_
    · simpa [base] using e.pc
    · simp [base, e.pc, loadInput, observe, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 3 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h1 ?_
    · simp [base, e.pc, s1]
    · simp [base, e.pc, s1, scale, observe]
    refine fetchedAt 10 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h2 ?_
    · simp [base, e.pc, s2, s1, scaled, BitVec.add_assoc]
    · simp [base, e.pc, s2, s1, scaled, BitVec.add_assoc, addBase, observe]
    refine fetchedAt 16 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h3 ?_
    · simp [base, e.pc, s3, s2, s1, scaled, BitVec.add_assoc]
    · simp [base, e.pc, s3, s2, s1, scaled, BitVec.add_assoc, storeOutput, observe, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 19 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h4 ?_
    · simp [base, e.pc, s4, s3, s2, s1, scaled, BitVec.add_assoc]
    · simp [base, e.pc, s4, s3, s2, s1, scaled, BitVec.add_assoc, Quic.Rd8.X86_64.clearStatus, observe]
    refine fetchedAt 21 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h5 (.done _)
    · simp [base, e.pc, s5, s4, s3, s2, s1, scaled, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s5, s4, s3, s2, s1, scaled, cleared, Cpu.undefBit, BitVec.add_assoc,
        Quic.Rd8.X86_64.returnInstruction, observe]
  · refine ⟨rfl, ?_, ?_⟩
    · intro a apart
      exact writeOutput_frame s.mem s.regs.rsi a value apart
    · intro i hi
      exact congrArg some (wordByte s.mem s.regs.rsi value i hi)
  · simp [registered, t, s5, s4, s3, s2, s1, scaled, cleared, Cpu.undefBit,
      e.running, nonvolatile, ambient, Flags.logic, Flags.add, Flags.fromResult, Flags.mulFlags]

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

end Quic.Space.X86_64

import Std.Tactic.BVDecide
import Expected.QuicHeapRoomX86
import Proofs.QuicHeapRoomContract
import Proofs.QuicRd8X86_64

namespace Quic.HeapRoom.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000

private def loadInput : Instr := ⟨.mov .d (.reg .rcx) (.mem {base := some .rdi}), 2⟩
private def one : Instr := ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
private def power : Instr := ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
private def subtract : Instr := ⟨.bin .sub .q (.reg .rax) (.imm 16), 4⟩
private def storeOutput : Instr := ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩

private theorem fetchedAt {base : Val} {s t u : Cpu} {events : List TraceEvent} {i : Instr}
    {event : TraceEvent} (n : Nat) (bounded : n < 20) (loaded : memoryImage base s.mem = image .linuxX86)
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
    (apart : ∀ i j, i < 20 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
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

private def shifted (s : Cpu) (n : Nat) : Cpu :=
  let d1 := s.undefBit.2
  let d2 := d1.undefBit.2
  let d3 := d2.undefBit.2
  let block := (1 : Val) <<< n
  {d3 with
    regs := {s.regs with rax := block}
    rip := s.rip + 3
    flags := Flags.shiftFlags .shl .q 1 block n s.undefBit.1 d1.undefBit.1 d2.undefBit.1 d3.flags}

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    step loadInput s = {s with regs := {s.regs with rcx := (input s).zeroExtend 64}, rip := s.rip + 2} := by
  simp [loadInput, input, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_and, BitVec.toNat_setWidth]
  rw [show (4294967295 : Nat) = 2^32 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem one_effect (s : Cpu) (live : s.ms = none) :
    step one s = {s with regs := {s.regs with rax := 1}, rip := s.rip + 5} := by
  simp [one, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.trunc, Size.mask,
    Value.writeView, Regs.set]

private theorem shift_effect (s : Cpu) (n : Nat) (valid : 6 ≤ n ∧ n ≤ 40)
    (atCount : s.regs.rcx = BitVec.ofNat 64 n) (oneValue : s.regs.rax = 1)
    (live : s.ms = none) : step power s = shifted s n := by
  have amount : Flags.shiftCount .q (s.regs.rcx.setWidth 8 &&& 255#8) = n := by
    simp [Flags.shiftCount, Regs.get, atCount, BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [show (255 : Nat) = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp [power, shifted, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc,
    Size.mask, allOnes, amount, Regs.get, Regs.set, Cpu.setFlags, Cpu.undefBit, oneValue, show n ≠ 0 by omega]

private theorem subtract_effect (s : Cpu) (live : s.ms = none) :
    step subtract s = {s with
      regs := {s.regs with rax := s.regs.rax - 16}
      flags := Flags.sub .q s.regs.rax 16 s.flags
      rip := s.rip + 4} := by
  simp [subtract, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.subResult]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step storeOutput s = {s with mem := s.mem.writeSize .q s.regs.rsi s.regs.rax, rip := s.rip + 3} := by
  simp [storeOutput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

private theorem replay (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let order := input s
  let value := result order
  let s1 := {s with regs := {s.regs with rcx := order.zeroExtend 64}, rip := s.rip + 2}
  let s2 := {s1 with regs := {s1.regs with rax := 1}, rip := s1.rip + 5}
  let s3 := shifted s2 order.toNat
  let s4 := {s3 with
    regs := {s3.regs with rax := value}
    flags := Flags.sub .q s3.regs.rax 16 s3.flags
    rip := s3.rip + 4}
  let s5 := {s4 with mem := s.mem.writeSize .q s.regs.rsi value, rip := s4.rip + 3}
  let s6 := cleared s5
  let t := {s6 with regs := {s6.regs with rsp := s.regs.rsp + 8}, rip := load.actualCall + 5}
  have h0 : step loadInput s = s1 := load_effect s e.running
  have h1 : step one s1 = s2 := one_effect s1 e.running
  have h2 : step power s2 = s3 := by
    apply shift_effect s2 order.toNat e.orderValid _ rfl e.running
    apply BitVec.eq_of_toNat_eq
    simp [s2, s1, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have h3 : step subtract s3 = s4 := by
    rw [subtract_effect s3 e.running]
    rw [show s3.regs.rax - 16 = value from room_shift order e.orderValid]
  have h4 : step storeOutput s4 = s5 := store_effect s4 e.running
  have h5 : step Quic.Rd8.X86_64.clearStatus s5 = s6 := clearRax s5 e.running
  have stack := output_preserves_return s.mem s.regs.rsi s.regs.rsp value e.outputStack
  have canon : canonical (s6.mem.readSize .q s6.regs.rsp) = true := by
    change canonical ((s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp) = true
    rw [stack]
    exact e.canonicalReturn
  have h6 : step Quic.Rd8.X86_64.returnInstruction s6 = t := by
    rw [ret s6 e.running canon]
    change ({s6 with
      regs := {s6.regs with rsp := s.regs.rsp + 8}
      rip := (s.mem.writeSize .q s.regs.rsi value).readSize .q s.regs.rsp} : Cpu) = t
    rw [stack, e.link]
  have loaded : memoryImage base s.mem = image .linuxX86 := by cases os <;> exact e.code
  have imageOut := stableImage loaded e.outputCode (value := value)
  have traceEq : trace os.profile ((registered os).publicKey load s) =
      [(base, some (s.regs.rdi,4), none), (base + 2, none, none), (base + 7, none, none),
       (base + 10, none, none), (base + 14, none, some (s.regs.rsi,8)),
       (base + 17, none, none), (base + 19, some (s.regs.rsp,8), none)] := by
    cases os <;> simp [Registered.trace, registered, OS.profile, base]
  refine ⟨t, ⟨by rw [traceEq]; rfl, ?_⟩, ?_, ?_, rfl⟩
  · rw [traceEq]
    refine fetchedAt 0 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h0 ?_
    · simp [base, e.pc, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, loadInput, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 2 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h1 ?_
    · simp [base, e.pc, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, one, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 7 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h2 ?_
    · simp [base, e.pc, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, power, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 10 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h3 ?_
    · simp [base, e.pc, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, subtract, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 14 (by decide) loaded e.running ?_ (by decide +kernel) ?_ h4 ?_
    · simp [base, e.pc, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, storeOutput, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 17 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h5 ?_
    · simp [base, e.pc, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.clearStatus, Ea.addr, Ea.offset, Regs.get]
    refine fetchedAt 19 (by decide) imageOut e.running ?_ (by decide +kernel) ?_ h6 (.done _)
    · simp [base, e.pc, s6, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc]
    · simp [base, e.pc, s6, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit, BitVec.add_assoc, observe, Quic.Rd8.X86_64.returnInstruction, Ea.addr, Ea.offset, Regs.get]
  · refine ⟨rfl, ?_, ?_⟩
    · intro a apart
      exact writeOutput_frame s.mem s.regs.rsi a value apart
    · intro i hi
      exact congrArg some (wordByte s.mem s.regs.rsi value i hi)
  · simp [registered, t, s6, s5, s4, s3, s2, s1, shifted, cleared, Cpu.undefBit,
      e.running, nonvolatile, ambient, Flags.logic, Flags.sub, Flags.fromResult,
      Cpu.setFlags]
    unfold Flags.shiftFlags
    simp [Flags.fromResult]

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

end Quic.HeapRoom.X86_64

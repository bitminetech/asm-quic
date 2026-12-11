import Proofs.QuicHistoryReserveX86Fetch

namespace Quic.HistoryReserve.X86_64

open X86

private def readWord (reg : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg reg) (.mem { base := some .rsi, disp := off }), len⟩

private def writeWord (reg : GPR) (off : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem { base := some .rdi, disp := off }) (.reg reg), len⟩

/-- The six MOV encodings that transfer the three words of one entry. -/
def decodeCopy : List UInt8 → Option Instr
  | 0x48 :: 0x8b :: 0x06 :: _ => some (readWord .rax 0 3)
  | 0x48 :: 0x8b :: 0x56 :: 8 :: _ => some (readWord .rdx 8 4)
  | 0x4c :: 0x8b :: 0x46 :: 16 :: _ => some (readWord .r8 16 4)
  | 0x48 :: 0x89 :: 0x07 :: _ => some (writeWord .rax 0 3)
  | 0x48 :: 0x89 :: 0x57 :: 8 :: _ => some (writeWord .rdx 8 4)
  | 0x4c :: 0x89 :: 0x47 :: 16 :: _ => some (writeWord .r8 16 4)
  | _ => none

def copyInstructions : List Instr :=
  [readWord .rax 0 3, readWord .rdx 8 4, readWord .r8 16 4,
    writeWord .rax 0 3, writeWord .rdx 8 4, writeWord .r8 16 4]

def copyOffsets : List Nat := [332, 335, 339, 343, 346, 350]

theorem copy_instructions :
    copyOffsets.map (fun i => decodeCopy (Linked.x86Bytes.drop i)) =
      copyInstructions.map some := by decide +kernel

private theorem load (s : Cpu) (reg : GPR) (off : Val) (len : Nat)
    (running : s.ms = none) :
    step (readWord reg off len) s =
      (s.setReg .q reg (s.mem.readSize .q (s.regs.rsi + off))).setRip
        (s.rip + BitVec.ofNat 64 len) := by
  simp [readWord, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setRip, Ea.addr, Ea.offset, Regs.get]

private theorem store (s : Cpu) (reg : GPR) (off : Val) (len : Nat)
    (running : s.ms = none) :
    step (writeWord reg off len) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.rdi + off) (s.regs.get reg)
        rip := s.rip + BitVec.ofNat 64 len } := by
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [writeWord, step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, full]

def copyMemory (m : Mem) (src dst : Val) : Mem :=
  (((m.writeSize .q dst (m.readSize .q src)).writeSize .q (dst + 8)
    (m.readSize .q (src + 8))).writeSize .q (dst + 16) (m.readSize .q (src + 16)))

/-- The complete entry is read before the first store. This proof does not
require the history source and destination ranges to be disjoint. -/
theorem copy_memory (s : Cpu) (running : s.ms = none) :
    ((copyInstructions.foldl (fun state instr => step instr state) s).mem) =
      copyMemory s.mem s.regs.rsi s.regs.rdi := by
  simp only [copyInstructions, List.foldl_cons, List.foldl_nil]
  rw [load s .rax 0 3 running,
    load _ .rdx 8 4 (by exact running),
    load _ .r8 16 4 (by exact running),
    store _ .rax 0 3 (by exact running),
    store _ .rdx 8 4 (by exact running),
    store _ .r8 16 4 (by exact running)]
  simp [copyMemory, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView]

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
      have eq : BitVec.ofNat 64 (i + 1) = BitVec.ofNat 64 i + 1 := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, Nat.add_mod]
      rw [eq] at h
      have assoc : base + (BitVec.ofNat 64 i + 1) = base + 1 + BitVec.ofNat 64 i := by ac_rfl
      rwa [assoc] at h
    simp only [Mem.writeN]
    rw [ih _ _ _ hs, Mem.read_write_ne _ _ _ _ h0]

theorem copy_frame (m : Mem) (src dst addr : Val)
    (outside : ∀ i < 24, addr ≠ dst + BitVec.ofNat 64 i) :
    (copyMemory m src dst).read addr = m.read addr := by
  have outsidePart (k : Nat) (fit : k + 8 ≤ 24) :
      ∀ i < 8, addr ≠ dst + BitVec.ofNat 64 k + BitVec.ofNat 64 i := by
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (k + i) (by omega)
  unfold copyMemory
  change (((m.writeN dst _ 8).writeN (dst + 8) _ 8).writeN (dst + 16) _ 8).read addr = _
  exact (writeN_frame _ _ _ _ 8 (outsidePart 16 (by decide))).trans
    ((writeN_frame _ _ _ _ 8 (outsidePart 8 (by decide))).trans
    (writeN_frame _ _ _ _ 8 (fun i hi => outside i (by omega))))

private theorem write_preserves_image (base : Val) (m : Mem) (address value : Val)
    (disjoint : ∀ i < 8, ∀ j < Linked.x86Bytes.length,
      address + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    memoryImage base (m.writeSize .q address value) = memoryImage base m := by
  unfold memoryImage
  apply List.map_congr_left
  intro j inside
  have bound : j < Linked.x86Bytes.length := List.mem_range.mp inside
  congr 1
  exact writeN_frame m address _ value 8 (fun i hi => (disjoint i hi j bound).symm)

/-- Execution of the exact fetched instruction sequence that copies one
history entry. The decoder runs against the current memory at every step. -/
inductive CopySteps (base : Val) : List Nat → Cpu → Cpu → Prop where
  | done (state : Cpu) : CopySteps base [] state state
  | next {index : Nat} {indices : List Nat} {before after : Cpu} {instruction : Instr} :
      before.rip = base + BitVec.ofNat 64 index →
      decodeCopy ((memoryImage base before.mem).drop index) = some instruction →
      CopySteps base indices (step instruction before) after →
      CopySteps base (index :: indices) before after

theorem fetched_copy (base : Val) (s : Cpu) (running : s.ms = none)
    (pc : s.rip = base + 332) (image : memoryImage base s.mem = Linked.x86Bytes)
    (disjoint : ∀ i < 24, ∀ j < Linked.x86Bytes.length,
      s.regs.rdi + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    ∃ out, CopySteps base copyOffsets s out ∧ out.rip = base + 354 ∧
      out.mem = copyMemory s.mem s.regs.rsi s.regs.rdi ∧ out.ms = none ∧
      out.regs.rsi = s.regs.rsi ∧ out.regs.rdi = s.regs.rdi ∧
      out.regs.rcx = s.regs.rcx ∧ memoryImage base out.mem = Linked.x86Bytes := by
  let a := step (readWord .rax 0 3) s
  let b := step (readWord .rdx 8 4) a
  let c := step (readWord .r8 16 4) b
  let d := step (writeWord .rax 0 3) c
  let e := step (writeWord .rdx 8 4) d
  let out := step (writeWord .r8 16 4) e
  have ea : a = (s.setReg .q .rax (s.mem.readSize .q (s.regs.rsi + 0))).setRip (s.rip + 3) :=
    load s .rax 0 3 running
  have eb : b = (a.setReg .q .rdx (a.mem.readSize .q (a.regs.rsi + 8))).setRip (a.rip + 4) :=
    load a .rdx 8 4 (by rw [ea]; exact running)
  have ec : c = (b.setReg .q .r8 (b.mem.readSize .q (b.regs.rsi + 16))).setRip (b.rip + 4) :=
    load b .r8 16 4 (by rw [eb, ea]; exact running)
  have ed : d = { c with mem := c.mem.writeSize .q (c.regs.rdi + 0) (c.regs.get .rax), rip := c.rip + 3 } :=
    store c .rax 0 3 (by rw [ec, eb, ea]; exact running)
  have ee : e = { d with mem := d.mem.writeSize .q (d.regs.rdi + 8) (d.regs.get .rdx), rip := d.rip + 4 } :=
    store d .rdx 8 4 (by rw [ed, ec, eb, ea]; exact running)
  have eu : out = { e with mem := e.mem.writeSize .q (e.regs.rdi + 16) (e.regs.get .r8), rip := e.rip + 4 } :=
    store e .r8 16 4 (by rw [ee, ed, ec, eb, ea]; exact running)
  have atA : a.rip = base + 335 := by rw [ea, Cpu.setRip, pc, BitVec.add_assoc]; rfl
  have atB : b.rip = base + 339 := by rw [eb, Cpu.setRip, atA, BitVec.add_assoc]; rfl
  have atC : c.rip = base + 343 := by rw [ec, Cpu.setRip, atB, BitVec.add_assoc]; rfl
  have atD : d.rip = base + 346 := by rw [ed]; change c.rip + 3 = _; rw [atC, BitVec.add_assoc]; rfl
  have atE : e.rip = base + 350 := by rw [ee]; change d.rip + 4 = _; rw [atD, BitVec.add_assoc]; rfl
  have atOut : out.rip = base + 354 := by rw [eu]; change e.rip + 4 = _; rw [atE, BitVec.add_assoc]; rfl
  have imageA : memoryImage base a.mem = Linked.x86Bytes := by rw [ea]; exact image
  have imageB : memoryImage base b.mem = Linked.x86Bytes := by rw [eb]; exact imageA
  have imageC : memoryImage base c.mem = Linked.x86Bytes := by rw [ec]; exact imageB
  have dstC : c.regs.rdi = s.regs.rdi := by rw [ec, eb, ea]; rfl
  have dstD : d.regs.rdi = s.regs.rdi := by rw [ed]; exact dstC
  have imageD : memoryImage base d.mem = Linked.x86Bytes := by
    rw [ed]
    change memoryImage base (c.mem.writeSize .q (c.regs.rdi + 0) (c.regs.get .rax)) = _
    rw [dstC]
    change memoryImage base (c.mem.writeSize .q (s.regs.rdi + 0#64) (c.regs.get .rax)) = _
    rw [BitVec.add_zero, write_preserves_image _ _ _ _ (fun i hi => disjoint i (by omega))]
    exact imageC
  have imageE : memoryImage base e.mem = Linked.x86Bytes := by
    rw [ee]
    change memoryImage base (d.mem.writeSize .q (d.regs.rdi + 8) (d.regs.get .rdx)) = _
    rw [dstD, write_preserves_image]
    · exact imageD
    intro i hi j hj
    change s.regs.rdi + BitVec.ofNat 64 8 + BitVec.ofNat 64 i ≠ _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact disjoint (8 + i) (by omega) j hj
  have decoded (index : Nat) (state : Cpu) (instr : Instr)
      (loaded : memoryImage base state.mem = Linked.x86Bytes)
      (fixed : decodeCopy (Linked.x86Bytes.drop index) = some instr) :
      decodeCopy ((memoryImage base state.mem).drop index) = some instr := by rwa [loaded]
  have p0 := decoded 332 s (readWord .rax 0 3) image (by decide +kernel)
  have p1 := decoded 335 a (readWord .rdx 8 4) imageA (by decide +kernel)
  have p2 := decoded 339 b (readWord .r8 16 4) imageB (by decide +kernel)
  have p3 := decoded 343 c (writeWord .rax 0 3) imageC (by decide +kernel)
  have p4 := decoded 346 d (writeWord .rdx 8 4) imageD (by decide +kernel)
  have p5 := decoded 350 e (writeWord .r8 16 4) imageE (by decide +kernel)
  have copied : out.mem = copyMemory s.mem s.regs.rsi s.regs.rdi := copy_memory s running
  refine ⟨out, .next pc p0 (.next atA p1 (.next atB p2 (.next atC p3
    (.next atD p4 (.next atE p5 (.done out)))))), atOut, copied, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eu, ee, ed, ec, eb, ea]
    exact running
  · rw [eu, ee, ed, ec, eb, ea]
    rfl
  · rw [eu, ee, ed, ec, eb, ea]
    rfl
  · rw [eu, ee, ed, ec, eb, ea]
    rfl
  · rw [copied, ← image]
    unfold memoryImage
    apply List.map_congr_left
    intro j inside
    have bound : j < Linked.x86Bytes.length := List.mem_range.mp inside
    apply congrArg UInt8.ofBitVec
    exact copy_frame _ _ _ _ (fun i hi => (disjoint i hi j bound).symm)

private def testCount : Instr := ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
private def jumpEmpty : Instr := ⟨.jcc .e 35, 2⟩

def decodeCopyGuard : List UInt8 → Option Instr
  | 0x48 :: 0x85 :: 0xc9 :: _ => some testCount
  | 0x74 :: 0x23 :: _ => some jumpEmpty
  | _ => none

/-- The exact x86-64 count guard exits before any history load when RCX is
zero. The undefined AF output has no effect on the choice. -/
theorem fetched_copy_guard (base : Val) (s : Cpu) (running : s.ms = none)
    (pc : s.rip = base + 327) (image : memoryImage base s.mem = Linked.x86Bytes)
    (validJump : canonical (base + 367) = true) :
    let tested := step testCount s
    let out := step jumpEmpty tested
    decodeCopyGuard ((memoryImage base s.mem).drop 327) = some testCount ∧
      tested.rip = base + 330 ∧
      decodeCopyGuard ((memoryImage base tested.mem).drop 330) = some jumpEmpty ∧
      out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none ∧
      out.rip = (if s.regs.rcx = 0 then base + 367 else base + 332) := by
  dsimp only
  let staged := s.undefBit
  let tested := (staged.2.setFlags (Flags.logic .q s.regs.rcx staged.1 s.flags)).setRip (s.rip + 3)
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have effect : step testCount s = tested := by
    simp [testCount, tested, staged, step, Cpu.stopped, running, Op.lockIllegal,
      Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem, Regs.get, Value.trunc,
      Size.mask, full, BitVec.and_self]
  rw [effect]
  have atTested : tested.rip = base + 330 := by
    change s.rip + 3 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have next : tested.rip + 2#64 = base + 332#64 := by
    rw [atTested, BitVec.add_assoc]
    rfl
  have target : base + 332#64 + 35#64 = base + 367#64 := by
    rw [BitVec.add_assoc]
    rfl
  have live : tested.ms = none := by
    simp [tested, staged, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, running]
  have flags : Cc.e.eval tested.flags = decide (s.regs.rcx = 0#64) := by
    simp [tested, Cpu.setFlags, Cpu.setRip, Flags.logic, Flags.fromResult,
      Cc.eval, Value.isZero, Value.trunc, Size.mask, full]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
  have jump : step jumpEmpty tested =
      tested.setRip (if s.regs.rcx = 0 then base + 367 else base + 332) := by
    change (if tested.stopped then tested else
      if Cc.e.eval tested.flags then tested.setRipChecked (tested.rip + 2#64 + 35#64)
      else tested.setRip (tested.rip + 2#64)) = _
    have valid : canonical (base + 367#64) = true := validJump
    change _ = tested.setRip (if s.regs.rcx = 0#64 then base + 367 else base + 332)
    simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, flags,
      decide_eq_true_eq, next]
    by_cases zero : s.regs.rcx = 0#64
    · simp only [zero, if_true, target, Cpu.setRipChecked, valid]
      rfl
    · simp only [zero, if_false]
      rfl
  rw [jump]
  have mem : tested.mem = s.mem := by simp [tested, staged, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]
  have regs : tested.regs = s.regs := by simp [tested, staged, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]
  refine ⟨?_, atTested, ?_, mem, regs, live, rfl⟩
  · rw [image]
    decide +kernel
  · rw [mem, image]
    decide +kernel

private def advanceSource : Instr := ⟨.bin .add .q (.reg .rsi) (.imm 24), 4⟩
private def advanceDestination : Instr := ⟨.bin .add .q (.reg .rdi) (.imm 24), 4⟩
private def decrementCount : Instr := ⟨.un .dec .q (.reg .rcx), 3⟩
private def jumpBack : Instr := ⟨.jmp (.rel (-40)), 2⟩

def decodeCopyAdvance : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xc6 :: 0x18 :: _ => some advanceSource
  | 0x48 :: 0x83 :: 0xc7 :: 0x18 :: _ => some advanceDestination
  | 0x48 :: 0xff :: 0xc9 :: _ => some decrementCount
  | 0xeb :: 0xd8 :: _ => some jumpBack
  | _ => none

theorem copy_advance_instructions :
    [354, 358, 362, 365].map (fun i => decodeCopyAdvance (Linked.x86Bytes.drop i)) =
      [advanceSource, advanceDestination, decrementCount, jumpBack].map some := by
  decide +kernel

end Quic.HistoryReserve.X86_64

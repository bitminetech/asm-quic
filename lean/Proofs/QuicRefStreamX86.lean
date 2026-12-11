import Expected.QuicRefStreamX86
import Proofs.QuicRefStreamContract
import Proofs.QuicRd8X86_64

namespace Quic.RefStream.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered
open Quic.Rd8.X86_64 (cleared clearRax ret writeOutput_frame output_preserves_return allOnes)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 7000000
set_option maxRecDepth 4096

private abbrev TraceEvent := Registered.TraceEvent

private def loadOffset : Instr := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}), 3⟩
private def addState : Instr := ⟨.bin .add .q (.reg .rcx) (.reg .rdi), 3⟩
private def loadIndex : Instr := ⟨.mov .d (.reg .r8) (.mem {base := some .rcx, disp := 4}), 4⟩
private def cmpCount : Instr := ⟨.bin .cmp .q (.reg .r8) (.mem {base := some .rdi, disp := 936}), 7⟩
private def boundJump : Instr := ⟨.jcc .ae 35, 2⟩
private def mulStride : Instr := ⟨.imulr .q .r9 (.reg .r8) (some 352), 7⟩
private def addTable : Instr := ⟨.bin .add .q (.reg .r9) (.mem {base := some .rdi, disp := 928}), 7⟩
private def slotPointer : Instr := ⟨.lea .q .r8 {base := some .rdi, index := some .r9}, 4⟩
private def cmpUsed : Instr := ⟨.bin .cmp .d (.mem {base := some .r8, disp := 4}) (.imm 0), 5⟩
private def unusedJump : Instr := ⟨.jcc .e 10, 2⟩
private def loadGen : Instr := ⟨.movx .zero .d .w .rax (.mem {base := some .r8}), 4⟩
private def cmpGen : Instr := ⟨.bin .cmp .w (.reg .rax) (.mem {base := some .rcx, disp := 2}), 4⟩
private def generationJump : Instr := ⟨.jcc .e 3, 2⟩
private def clearSlot : Instr := ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩
private def storeOutput : Instr := ⟨.mov .q (.mem {base := some .rdx}) (.reg .r9), 3⟩

private theorem fetchedAt {base : Val} {s t u : Cpu} {events : List TraceEvent} {i : Instr}
    {event : TraceEvent} (n : Nat) (bounded : n < 63) (loaded : memoryImage base s.mem = image .linuxX86)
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
    (apart : ∀ i j, i < 63 → j < 8 → base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j) :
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


private theorem glue {base : Val} {s t u : Cpu} {a b : List TraceEvent}
    (first : Fetched base s a t) (next : Fetched base t b u) :
    Fetched base s (a ++ b) u := by
  induction first with
  | done => exact next
  | next alive fetch _ ih => exact .next alive fetch (ih next)

private def scaled (s : Cpu) : Cpu :=
  let (sf, s₁) := s.undefBit
  let (zf, s₂) := s₁.undefBit
  let (af, s₃) := s₂.undefBit
  let (pf, s₄) := s₃.undefBit
  let overflow := Value.imulOverflow .q s.regs.r8 352
  {s₄ with
    regs := {s.regs with r9 := s.regs.r8 * 352}
    flags := Flags.mulFlags overflow sf zf af pf s.flags
    rip := s.rip + 7}

private theorem signed_qword (word : Val) : Value.sval .q word = word.toInt := by
  rw [BitVec.toInt_eq_msb_cond]
  simp only [Value.sval, Value.uval, Value.trunc_q]
  rfl

private theorem scale_low (word : Val) : (Value.imulPair .q word 352#64).1 = word * 352#64 := by
  unfold Value.imulPair
  rw [signed_qword, signed_qword]
  let product := word.toInt * (352 : Val).toInt
  change BitVec.ofNat 64 ((product % 2 ^ 128).toNat % 2 ^ 64) = word * 352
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
  rw [show product = word.toInt * (352 : Val).toInt by rfl, BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem scale_effect (s : Cpu) (live : s.ms = none) :
    step mulStride s = scaled s := by
  simp [mulStride, scaled, step, Cpu.stopped, live, Op.lockIllegal, X86.imulrEncodable,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask,
      show (Size.q != Size.b) = true by decide]
  rw [show s.regs.r8 &&& 18446744073709551615#64 = s.regs.r8 from BitVec.and_allOnes]
  rw [scale_low]
  exact ⟨rfl, rfl⟩

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step storeOutput s = {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.r9, rip := s.rip + 3} := by
  simp [storeOutput, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Value.trunc, Size.mask, allOnes]

private theorem jcc (s : Cpu) (cc : Cc) (delta : BitVec 64) (live : s.ms = none)
    (canon : Cc.eval cc s.flags = true → canonical (s.rip + 2 + delta) = true) :
    step ⟨.jcc cc delta, 2⟩ s =
      {s with rip := if Cc.eval cc s.flags then s.rip + 2 + delta else s.rip + 2} := by
  cases h : Cc.eval cc s.flags
  · simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, h]
  · have ok : canonical (s.rip + 2#64 + delta) = true := canon h
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, h, ok]

private theorem comparisonCarry (a b : Val) (flags : Flags) :
    (Flags.sub .q a b flags).cf = decide (a.toNat < b.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval]

private theorem indexWiden (v : BitVec 32) : (v.setWidth 64).toNat = v.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  have := v.isLt
  omega

private theorem maskWiden (w : Val) (n : Nat) (small : n ≤ 64) :
    w &&& BitVec.ofNat 64 (2 ^ n - 1) = (w.setWidth n).setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have le : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) small
  rw [Nat.mod_eq_of_lt (by have := Nat.two_pow_pos n; omega), Nat.and_two_pow_sub_one_eq_mod]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos n)) le)).symm

private theorem wideZero {n : Nat} (v : BitVec n) (small : n ≤ 64) :
    (v.setWidth 64 == 0#64) = (v == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro zero
    have eq := congrArg (BitVec.setWidth n) zero
    simpa [BitVec.setWidth_setWidth_of_le v small] using eq
  · intro zero
    simp [zero]

private def headerEnd (base : Val) (s : Cpu) : Cpu :=
  let addFlags := Flags.add .q (refOffset s) s.regs.rdi s.flags
  let flags := Flags.sub .q ((index s).setWidth 64) (count s) addFlags
  {s with
    regs := {s.regs with rcx := refAddr s, r8 := (index s).setWidth 64}
    flags := flags
    rip := if (index s).toNat < (count s).toNat then base + 19 else base + 54}

private theorem readHeader (base : Val) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = base) (loaded : memoryImage base s.mem = image .linuxX86)
    (canon : canonical (base + 54) = true) :
    Fetched base s
      [(base, some (s.regs.rsi,8), none), (base + 3, none, none),
       (base + 6, some (refAddr s + 4,4), none), (base + 10, some (s.regs.rdi + 936,8), none),
       (base + 17, none, none)] (headerEnd base s) := by
  let a := {s with regs := {s.regs with rcx := refOffset s}, rip := base + 3}
  let b := {a with
    regs := {a.regs with rcx := refAddr s}
    flags := Flags.add .q (refOffset s) s.regs.rdi s.flags
    rip := base + 6}
  let c := {b with regs := {b.regs with r8 := (index s).setWidth 64}, rip := base + 10}
  let d := {c with flags := Flags.sub .q ((index s).setWidth 64) (count s) b.flags, rip := base + 17}
  have h0 : step loadOffset s = a := by
    simp [loadOffset, refOffset, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, a, pc]
  have h3 : step addState a = b := by
    simp [addState, refAddr, a, b, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult,
      BitVec.add_comm, BitVec.add_assoc]
    rw [BitVec.add_comm (3#64), BitVec.add_assoc]; rfl
  have h6 : step loadIndex b = c := by
    simp [loadIndex, index, a, b, c, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, BitVec.add_assoc]
    exact maskWiden _ 32 (by decide)
  have h10 : step cmpCount c = d := by
    simp [cmpCount, count, a, b, c, d, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Regs.get, Value.trunc, Value.writeView, Size.mask, allOnes, BitVec.add_assoc]
  have h17 : step boundJump d = headerEnd base s := by
    have ok : canonical (d.rip + 2#64 + 35#64) = true := by
      simpa [d, BitVec.add_assoc] using canon
    rw [boundJump, jcc d .ae 35 live (fun _ => ok)]
    change ({d with rip := if !(Flags.sub .q ((index s).setWidth 64) (count s) b.flags).cf then _ else _} : Cpu) = _
    rw [comparisonCarry, indexWiden]
    by_cases range : (index s).toNat < (count s).toNat <;>
      simp [d, c, b, a, headerEnd, range, BitVec.add_assoc]
  refine fetchedAt 0 (by decide) loaded live (by simpa using pc) (by decide +kernel) ?_ h0 ?_
  · simp [observe, loadOffset, pc, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
  refine fetchedAt (s := a) 3 (by decide) loaded live rfl (by decide +kernel) ?_ h3 ?_
  · rfl
  refine fetchedAt (s := b) 6 (by decide) loaded live rfl (by decide +kernel) ?_ h6 ?_
  · simp [observe, loadIndex, b, a, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
  refine fetchedAt (s := c) 10 (by decide) loaded live rfl (by decide +kernel) ?_ h10 ?_
  · simp [observe, cmpCount, c, b, a, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
  refine fetchedAt (s := d) 17 (by decide) loaded live rfl (by decide +kernel) ?_ h17 (.done _)
  · rfl

private def usedWord (s : Cpu) : Val := s.mem.readSize .d (slotAddr s + 4)

private def slotEnd (base : Val) (origin s : Cpu) : Cpu :=
  let a := scaled s
  let flags := Flags.add .q a.regs.r9 (table origin) a.flags
  let cmp := Flags.sub .d (usedWord origin) 0 flags
  {a with
    regs := {a.regs with r9 := (input origin).slotOffset, r8 := slotAddr origin}
    flags := cmp
    rip := if (input origin).used = 0#32 then base + 54 else base + 44}

private theorem flagsZero32 (word : Val) (f : Flags) :
    (Flags.sub .d word 0 f).zf = ((word.setWidth 32) == 0#32) := by
  have norm := maskWiden word 32 (by decide)
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask]
  simp only [BitVec.sub_zero, BitVec.and_assoc, BitVec.and_self]
  change (word - 0#64 &&& 4294967295#64 == 0#64) = _
  rw [BitVec.sub_zero]
  rw [show word &&& 4294967295#64 = (word.setWidth 32).setWidth 64 from norm]
  exact wideZero _ (by decide)

private theorem readSlot (base : Val) (origin s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 19) (loaded : memoryImage base s.mem = image .linuxX86)
    (canon : canonical (base + 54) = true)
    (memory : s.mem = origin.mem) (stateReg : s.regs.rdi = origin.regs.rdi)
    (indexReg : s.regs.r8 = (index origin).setWidth 64) :
    Fetched base s
      [(base + 19, none, none), (base + 26, some (origin.regs.rdi + 928,8), none),
        (base + 33, none, none), (base + 37, some (slotAddr origin + 4,4), none),
        (base + 42, none, none)] (slotEnd base origin s) := by
  let a := scaled s
  let b := {a with
    regs := {a.regs with r9 := (input origin).slotOffset}
    flags := Flags.add .q a.regs.r9 (table origin) a.flags
    rip := base + 33}
  let c := {b with regs := {b.regs with r8 := slotAddr origin}, rip := base + 37}
  let d := {c with flags := Flags.sub .d (usedWord origin) 0 b.flags, rip := base + 42}
  have apc : a.rip = base + 26 := by simp [a, scaled, Cpu.undefBit, pc, BitVec.add_assoc]
  have amem : a.mem = origin.mem := memory
  have ardi : a.regs.rdi = origin.regs.rdi := stateReg
  have ar9 : a.regs.r9 = (index origin).setWidth 64 * 352 := by
    simp [a, scaled, Cpu.undefBit, indexReg]
  have aLive : a.ms = none := live
  have tableEq : origin.mem.readSize .q (origin.regs.rdi + 928#64) = table origin := rfl
  have h26 : step addTable a = b := by
    have computed : a.regs.r9 + table origin = (input origin).slotOffset := by
      rw [ar9, BitVec.add_comm]; exact (selected_arithmetic _ _).symm
    simp [addTable, step, Cpu.stopped, aLive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult,
      Ea.addr, Ea.offset, b, amem, ardi, apc, tableEq, computed, BitVec.add_assoc]
  have h33 : step slotPointer b = c := by
    have bLive : b.ms = none := live
    simp [slotPointer, step, Cpu.stopped, bLive, aLive, Op.lockIllegal, Cpu.setReg, Cpu.setRip, Ea.offset,
      Regs.get, Regs.set, Value.writeView, Scale.toVal, b, c, slotAddr, Input.slotOffset, input,
      ardi, BitVec.add_assoc]
  have h37 : step cmpUsed c = d := by
    have cLive : c.ms = none := live
    simp [cmpUsed, step, Cpu.stopped, cLive, aLive, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset,
      Regs.get, Value.trunc, Value.writeView, Size.mask, allOnes, b, c, d, amem, usedWord, BitVec.add_assoc]
  have h42 : step unusedJump d = slotEnd base origin s := by
    have ok : canonical (d.rip + 2#64 + 10#64) = true := by simpa [d, BitVec.add_assoc] using canon
    rw [unusedJump, jcc d .e 10 live (fun _ => ok)]
    change ({d with rip := if (Flags.sub .d (usedWord origin) 0 b.flags).zf then _ else _} : Cpu) = _
    rw [flagsZero32]
    have same : (usedWord origin).setWidth 32 = (input origin).used := rfl
    rw [same]
    by_cases empty : (input origin).used = 0#32 <;>
      simp [d, c, b, slotEnd, a, empty, BitVec.add_assoc]
  refine fetchedAt 19 (by decide) loaded live pc (by decide +kernel) ?_ (scale_effect s live) ?_
  · simp [observe, mulStride, pc]
  refine fetchedAt (s := a) 26 (by decide) loaded live apc (by decide +kernel) ?_ h26 ?_
  · simp [observe, addTable, apc, ardi, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
  refine fetchedAt (s := b) 33 (by decide) loaded live rfl (by decide +kernel) ?_ h33 ?_
  · rfl
  refine fetchedAt (s := c) 37 (by decide) loaded live rfl (by decide +kernel) ?_ h37 ?_
  · simp [observe, cmpUsed, c, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
  refine fetchedAt (s := d) 42 (by decide) loaded live rfl (by decide +kernel) ?_ h42 (.done _)
  · rfl

private def genWord (s : Cpu) : Val := s.mem.readSize .w (slotAddr s)
private def refGenWord (s : Cpu) : Val := s.mem.readSize .w (refAddr s + 2)

private def generationEnd (base : Val) (origin s : Cpu) : Cpu :=
  let gen := (input origin).generation
  let ref := (input origin).refGeneration
  {s with
    regs := {s.regs with rax := gen.setWidth 64}
    flags := Flags.sub .w (gen.setWidth 64) (refGenWord origin) s.flags
    rip := if gen = ref then base + 57 else base + 54}

private theorem flagsEqual16 (a b : Val) (f : Flags) :
    (Flags.sub .w a b f).zf = (a.setWidth 16 == b.setWidth 16) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask]
  simp only [BitVec.and_assoc, BitVec.and_self]
  change ((a - b) &&& 65535#64 == 0#64) = _
  rw [show (a - b) &&& 65535#64 = _ from maskWiden (a - b) 16 (by decide), wideZero _ (by decide)]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  bv_omega

private theorem readGeneration (base : Val) (origin s : Cpu) (live : s.ms = none)
    (pc : s.rip = base + 44) (loaded : memoryImage base s.mem = image .linuxX86)
    (canon : canonical (base + 57) = true)
    (memory : s.mem = origin.mem) (refReg : s.regs.rcx = refAddr origin)
    (slotReg : s.regs.r8 = slotAddr origin) :
    Fetched base s
      [(base + 44, some (slotAddr origin,2), none), (base + 48, some (refAddr origin + 2,2), none),
        (base + 52, none, none)] (generationEnd base origin s) := by
  let gen := (input origin).generation
  let ref := (input origin).refGeneration
  let a := {s with regs := {s.regs with rax := gen.setWidth 64}, rip := base + 48}
  let b := {a with flags := Flags.sub .w (gen.setWidth 64) (refGenWord origin) s.flags, rip := base + 52}
  have h44 : step loadGen s = a := by
    simp [loadGen, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes,
      a, pc, memory, slotReg, gen, input, BitVec.add_assoc]
    unfold Value.zext
    simp only [Value.trunc, Size.mask]
    change ((origin.mem.readSize .w (slotAddr origin) &&& 65535#64) &&& 4294967295#64) = _
    rw [BitVec.and_assoc, show 65535#64 &&& 4294967295#64 = 65535#64 by decide]
    exact maskWiden _ 16 (by decide)
  have h48 : step cmpGen a = b := by
    simp [cmpGen, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Ea.addr, Ea.offset, Regs.get, Value.trunc, Value.writeView, Size.mask, allOnes,
      a, b, memory, refReg, refGenWord, BitVec.add_assoc]
    have narrow : gen.setWidth 64 &&& 65535#64 = gen.setWidth 64 := by
      rw [show gen.setWidth 64 &&& 65535#64 = _ from maskWiden (gen.setWidth 64) 16 (by decide)]
      simp
    rw [narrow]
  have h52 : step generationJump b = generationEnd base origin s := by
    have ok : canonical (b.rip + 2#64 + 3#64) = true := by simpa [b, BitVec.add_assoc] using canon
    rw [generationJump, jcc b .e 3 live (fun _ => ok)]
    change ({b with rip := if (Flags.sub .w (gen.setWidth 64) (refGenWord origin) s.flags).zf then _ else _} : Cpu) = _
    rw [flagsEqual16]
    have genLow : (gen.setWidth 64).setWidth 16 = gen := by simp
    have refLow : (refGenWord origin).setWidth 16 = ref := rfl
    rw [genLow, refLow]
    by_cases same : gen = ref <;> simp [b, a, generationEnd, gen, ref, same, BitVec.add_assoc]
  refine fetchedAt 44 (by decide) loaded live pc (by decide +kernel) ?_ h44 ?_
  · simp [observe, loadGen, pc, slotReg, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
  refine fetchedAt (s := a) 48 (by decide) loaded live rfl (by decide +kernel) ?_ h48 ?_
  · simp [observe, cmpGen, a, refReg, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
  refine fetchedAt (s := b) 52 (by decide) loaded live rfl (by decide +kernel) ?_ h52 (.done _)
  · rfl

private def clearedSlot (s : Cpu) : Cpu :=
  let (af, s) := s.undefBit
  {s with regs := {s.regs with r9 := 0}, flags := Flags.logic .d 0 af s.flags, rip := s.rip + 3}

private theorem clearSlot_effect (s : Cpu) (live : s.ms = none) :
    step clearSlot s = clearedSlot s := by
  simp [clearSlot, clearedSlot, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask]

private def returnEnd (continuation : Val) (s : Cpu) (miss : Bool) : Cpu :=
  let a := if miss then clearedSlot s else s
  let b := {a with mem := s.mem.writeSize .q s.regs.rdx a.regs.r9, rip := a.rip + 3}
  let c := cleared b
  {c with regs := {c.regs with rsp := s.regs.rsp + 8}, rip := continuation}

private theorem finish (base continuation : Val) (s : Cpu) (miss : Bool)
    (live : s.ms = none) (pc : s.rip = if miss then base + 54 else base + 57)
    (loaded : memoryImage base s.mem = image .linuxX86)
    (link : s.mem.readSize .q s.regs.rsp = continuation)
    (canonicalLink : canonical continuation = true)
    (outStack : ∀ i j, i < 8 → j < 8 → s.regs.rsp + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j)
    (outCode : ∀ i j, i < 63 → j < 8 → base + BitVec.ofNat 64 i ≠ s.regs.rdx + BitVec.ofNat 64 j) :
    Fetched base s
      ((if miss then [(base + 54, none, none)] else []) ++
        [(base + 57, none, some (s.regs.rdx,8)), (base + 60, none, none),
          (base + 62, some (s.regs.rsp,8), none)]) (returnEnd continuation s miss) := by
  let a := if miss then clearedSlot s else s
  let b := {a with mem := s.mem.writeSize .q s.regs.rdx a.regs.r9, rip := a.rip + 3}
  let c := cleared b
  have arip : a.rip = base + 57 := by
    cases miss <;> simp [a, clearedSlot, Cpu.undefBit, pc, BitVec.add_assoc]
  have brip : b.rip = base + 60 := by simp [b, arip, BitVec.add_assoc]
  have crip : c.rip = base + 62 := by simp [c, cleared, Cpu.undefBit, brip, BitVec.add_assoc]
  have aCode : memoryImage base a.mem = image .linuxX86 := by cases miss <;> exact loaded
  have aLive : a.ms = none := by cases miss <;> exact live
  have aMem : a.mem = s.mem := by cases miss <;> rfl
  have aOut : a.regs.rdx = s.regs.rdx := by cases miss <;> rfl
  have aStack : a.regs.rsp = s.regs.rsp := by cases miss <;> rfl
  have h57 : step storeOutput a = b := by rw [store_effect a aLive, aMem, aOut]
  have h60 : step Quic.Rd8.X86_64.clearStatus b = c := clearRax b aLive
  have stack := output_preserves_return s.mem s.regs.rdx s.regs.rsp a.regs.r9 outStack
  have cLink : c.mem.readSize .q c.regs.rsp = continuation := by
    change (s.mem.writeSize .q s.regs.rdx a.regs.r9).readSize .q a.regs.rsp = _
    rw [aStack, stack, link]
  have h62 : step Quic.Rd8.X86_64.returnInstruction c = returnEnd continuation s miss := by
    rw [ret c aLive (cLink.symm ▸ canonicalLink), cLink]
    simp [returnEnd, c, b, a, aStack, cleared, Cpu.undefBit]
  have imageOut := stableImage loaded outCode (value := a.regs.r9)
  have tail : Fetched base a
      [(base + 57, none, some (s.regs.rdx,8)), (base + 60, none, none),
        (base + 62, some (s.regs.rsp,8), none)] (returnEnd continuation s miss) := by
    refine fetchedAt 57 (by decide) aCode aLive arip (by decide +kernel) ?_ h57 ?_
    · simp [observe, storeOutput, arip, aOut, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Size.bytes]
    refine fetchedAt (s := b) 60 (by decide) imageOut aLive brip (by decide +kernel) ?_ h60 ?_
    · simp [observe, Quic.Rd8.X86_64.clearStatus, brip]
    refine fetchedAt (s := c) 62 (by decide) imageOut aLive crip (by decide +kernel) ?_ h62 (.done _)
    · simp [observe, Quic.Rd8.X86_64.returnInstruction, crip, c, cleared, Cpu.undefBit, b, aStack, arip, BitVec.add_assoc]
  cases miss
  · exact tail
  · refine fetchedAt 54 (by decide) loaded live pc (by decide +kernel) ?_ (clearSlot_effect s live) tail
    simp [observe, clearSlot, pc]

private theorem wordByPath (s : Cpu) :
    (input s).word = if (input s).path = .live then (input s).slotOffset else 0 := by
  have low : ((input s).generation.setWidth 32).setWidth 16 = (input s).generation := by simp
  simpa [Input.word, Input.slotOffset, Input.path, low] using
    result_of_path (input s).table (input s).count (input s).index (input s).refGeneration
      (fun _ => ((input s).used, (input s).generation.setWidth 32))

private theorem replay (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    ∃ t, (registered os).fetched load s (trace os.profile ((registered os).publicKey load s)) t ∧
      (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
  let base := load.actualEntry
  let continuation := load.actualCall + 5
  let head := headerEnd base s
  let slot := slotEnd base s head
  let generation := generationEnd base s slot
  let k := (registered os).publicKey load s
  let word := (input s).word
  have loaded : memoryImage base s.mem = image .linuxX86 := by cases os <;> exact e.code
  have headerRun := readHeader base s e.running e.pc loaded e.canonicalFailure
  have slotRun (valid : (index s).toNat < (count s).toNat) :=
    readSlot base s head e.running (by simp [head, headerEnd, valid]) loaded e.canonicalFailure rfl rfl rfl
  have genRun (used : (input s).used ≠ 0#32) :=
    readGeneration base s slot e.running (by simp [slot, slotEnd, used]) loaded e.canonicalSuccess rfl rfl rfl
  have makeResult (stage : Cpu) (miss : Bool) (events : List TraceEvent)
      (ran : Fetched base s events stage)
      (pc : stage.rip = if miss then base + 54 else base + 57)
      (sameMem : stage.mem = s.mem) (alive : stage.ms = none)
      (stackAddr : stage.regs.rsp = s.regs.rsp) (outputAddr : stage.regs.rdx = s.regs.rdx)
      (saved : nonvolatile stage = nonvolatile s) (env : ambient stage = ambient s)
      (value : (if miss then 0 else stage.regs.r9) = word)
      (obs : events ++ ((if miss then [(base + 54, none, none)] else []) ++
        [(base + 57, none, some (s.regs.rdx,8)), (base + 60, none, none),
          (base + 62, some (s.regs.rsp,8), none)]) = trace os.profile k) :
      ∃ t, (registered os).fetched load s (trace os.profile k) t ∧
        (registered os).Output s t ∧ (registered os).returned load s t ∧ (registered os).status t = some 0 := by
    let t := returnEnd continuation stage miss
    have can : canonical continuation = true := by simpa only [continuation, ← e.link] using e.canonicalReturn
    have endRun := finish base continuation stage miss alive pc (sameMem.symm ▸ loaded)
      (by rw [sameMem, stackAddr]; exact e.link) can
      (by simpa only [stackAddr, outputAddr] using e.outputStack)
      (by simpa only [outputAddr] using e.outputCode)
    have endRun' : Fetched base stage
        ((if miss then [(base + 54, none, none)] else []) ++
          [(base + 57, none, some (s.regs.rdx,8)), (base + 60, none, none), (base + 62, some (s.regs.rsp,8), none)]) t := by
      simpa only [stackAddr, outputAddr, t] using endRun
    have mem : t.mem = s.mem.writeSize .q s.regs.rdx word := by
      have reg := value.symm
      cases miss
      · change stage.regs.r9 = word at value
        change stage.mem.writeSize .q stage.regs.rdx stage.regs.r9 = _
        rw [sameMem, outputAddr, value]
      · change 0#64 = word at value
        change stage.mem.writeSize .q stage.regs.rdx 0#64 = _
        rw [sameMem, outputAddr, value]
    refine ⟨t, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · change (trace os.profile k).length = steps (input s).path
      generalize same : (input s).path = p
      cases os <;> cases p <;> simp [trace, k, registered, OS.profile, x86, same, steps]
    · rw [← obs]
      exact glue ran endRun'
    · refine ⟨mem, ?_, ?_⟩
      · intro addr apart
        change t.mem.read addr = s.mem.read addr
        rw [mem]
        exact writeOutput_frame _ _ _ word apart
      · intro i hi
        change some (t.mem.read (s.regs.rdx + BitVec.ofNat 64 i)) = _
        rw [mem]
        exact congrArg some (wordByte s.mem s.regs.rdx word i hi)
    · refine ⟨rfl, ?_, ?_, ?_, ?_⟩
      · cases miss <;> exact congrArg (· + 8) stackAddr
      · cases miss <;> exact alive
      · cases miss <;> exact saved
      · cases miss <;> exact env
    · cases miss <;> rfl
  by_cases valid : (index s).toNat < (count s).toNat
  · by_cases used : (input s).used = 0#32
    · have pathEq : (input s).path = .unused := by
        unfold Input.path path
        change (if (index s).toNat < (count s).toNat then _ else _) = _
        simp [valid, used]
      refine makeResult slot true _ (glue headerRun (slotRun valid))
        (by simp [slot, slotEnd, used]) rfl e.running rfl rfl rfl rfl ?_ ?_
      · simp [word, wordByPath, pathEq]
      · cases os <;> simp only [trace, k, registered, OS.profile, pathEq] <;>
          simp [x86, base, Input.slotOffset, input, slotAddr, refAddr]
    · have ran := glue (glue headerRun (slotRun valid)) (genRun used)
      by_cases matchGen : (input s).generation = (input s).refGeneration
      · have pathEq : (input s).path = .live := by
          unfold Input.path path
          change (if (index s).toNat < (count s).toNat then
            if (input s).used = 0#32 then _ else if (input s).generation = (input s).refGeneration then _ else _ else _) = _
          simp [valid, used, matchGen]
        refine makeResult generation false _ ran (by simp [generation, generationEnd, matchGen])
          rfl e.running rfl rfl rfl rfl ?_ ?_
        · simp [word, wordByPath, pathEq, generation, generationEnd, slot, slotEnd]
        · cases os <;> simp only [trace, k, registered, OS.profile, pathEq] <;>
            simp [x86, base, Input.slotOffset, input, slotAddr, refAddr]
      · have pathEq : (input s).path = .stale := by
          unfold Input.path path
          change (if (index s).toNat < (count s).toNat then
            if (input s).used = 0#32 then _ else if (input s).generation = (input s).refGeneration then _ else _ else _) = _
          simp [valid, used, matchGen]
        refine makeResult generation true _ ran (by simp [generation, generationEnd, matchGen])
          rfl e.running rfl rfl rfl rfl ?_ ?_
        · simp [word, wordByPath, pathEq]
        · cases os <;> simp only [trace, k, registered, OS.profile, pathEq] <;>
            simp [x86, base, Input.slotOffset, input, slotAddr, refAddr]
  · have pathEq : (input s).path = .outOfTable := by
      unfold Input.path path
      change (if (index s).toNat < (count s).toNat then _ else _) = _
      simp [valid]
    refine makeResult head true _ headerRun (by simp [head, headerEnd, valid])
      rfl e.running rfl rfl rfl rfl ?_ ?_
    · simp [word, wordByPath, pathEq]
    · cases os <;> simp only [trace, k, registered, OS.profile, pathEq] <;>
        simp [x86, base, refAddr]


private theorem fetchBounded (os : OS) (entry pc : Val)
    (valid : (Region.mk entry 63).Valid) (event : Event)
    (membership : event ∈ fetchEventsAt os.profile entry pc) :
    Fits ⟨entry, 63⟩ event := by
  have isX86 : x86 os.profile = true := by cases os <;> rfl
  have notRV : os.profile ≠ .linuxRV := by cases os <;> decide
  simp only [fetchEventsAt, notRV, false_and, if_false] at membership
  obtain ⟨⟨off, width⟩, atSite, rfl⟩ := List.mem_map.mp membership
  obtain ⟨inImage, hit⟩ := List.mem_filter.mp atSite
  have offset : off = (pc - entry).toNat := by simpa only [beq_iff_eq] using hit
  have address : pc = entry + BitVec.ofNat 64 off := by
    have normalized : BitVec.ofNat 64 (pc - entry).toNat = pc - entry := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pc - entry).isLt]
    rw [offset, normalized, BitVec.add_comm, BitVec.sub_add_cancel]
  have all : (fetchSites os.profile).all (fun (start, n) => decide (start + n ≤ 63 ∧ 0 < n)) = true := by
    cases os <;> decide
  have checked := of_decide_eq_true (List.all_eq_true.mp all (off,width) inImage)
  rw [address]
  exact offset_fits entry 63 off width valid checked.1 checked.2

private theorem dataBounded (os : OS) (k : Registered.Public) (n : Nat) (e : Event)
    (refIndex : Fits ⟨k.state, n⟩ ⟨.read, k.state + k.refOffset + 4, 4⟩)
    (refGen : Fits ⟨k.state, n⟩ ⟨.read, k.state + k.refOffset + 2, 2⟩)
    (ct : Fits ⟨k.state, n⟩ ⟨.read, k.state + 936, 8⟩)
    (tb : Fits ⟨k.state, n⟩ ⟨.read, k.state + 928, 8⟩)
    (used : k.path ≠ .outOfTable → Fits ⟨k.state, n⟩ ⟨.read, k.state + k.slotOffset + 4, 4⟩)
    (gen : k.path ≠ .outOfTable → Fits ⟨k.state, n⟩ ⟨.read, k.state + k.slotOffset, 2⟩)
    (step : Registered.TraceEvent) (seen : step ∈ trace os.profile k)
    (access : e ∈ datums step) :
    match e.kind with
    | .read => Fits ⟨k.refWord, 8⟩ e ∨ Fits ⟨k.state, n⟩ e ∨ Fits ⟨k.stack, os.profile.stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False := by
  have out : Fits ⟨k.output, 8⟩ ⟨.write, k.output, 8⟩ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ref : Fits ⟨k.refWord, 8⟩ ⟨.read, k.refWord, 8⟩ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have stack : Fits ⟨k.stack, os.profile.stack⟩ ⟨.read, k.stack, 8⟩ := by
    cases os <;> exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  cases os <;> cases h : k.path <;>
    simp [trace, x86, OS.profile, h, List.mem_cons] at seen <;>
    simp [h] at used gen <;>
    (iterate 22
      all_goals
        first
        | subst step
        | (rcases seen with rfl | seen)
        | skip) <;>
    simp [datums] at access <;> subst e <;>
    first
    | exact out
    | exact Or.inl ref
    | exact Or.inr (Or.inl refIndex)
    | exact Or.inr (Or.inl refGen)
    | exact Or.inr (Or.inl ct)
    | exact Or.inr (Or.inl tb)
    | exact Or.inr (Or.inl used)
    | exact Or.inr (Or.inl gen)
    | exact Or.inr (Or.inr stack)

private theorem bounded (os : OS) (load : Load os.profile) (s : Cpu) (e : Entry os load s) :
    Registered.Footprint os.profile ((registered os).publicKey load s) (stateSize s) := by
  obtain ⟨layout, size⟩ := e.layout
  let k := (registered os).publicKey load s
  have valid : (Region.mk k.state (stateSize s)).Valid := by
    change s.regs.rdi.toNat + stateSize s ≤ 2 ^ 64
    exact size ▸ layout.stateExtent
  have header : 944 ≤ stateSize s := size ▸ table_header_fits layout
  have refFits (off wid : Nat) (inside : off + wid ≤ 16) (pos : 0 < wid) :
      Fits ⟨k.state, stateSize s⟩ ⟨.read, k.state + k.refOffset + BitVec.ofNat 64 off, wid⟩ := by
    have extent : k.refOffset.toNat + 16 ≤ stateSize s := size ▸ layout.refInState
    rw [BitVec.add_assoc, ← (show BitVec.ofNat 64 k.refOffset.toNat = k.refOffset from BitVec.ofNat_toNat ..), ← BitVec.ofNat_add]
    exact offset_fits k.state (stateSize s) (k.refOffset.toNat + off) wid valid (by omega) pos
  have slotFits (pathValid : k.path ≠ .outOfTable) (off wid : Nat) (inside : off + wid ≤ 352) (pos : 0 < wid) :
      Fits ⟨k.state, stateSize s⟩ ⟨.read, k.state + k.slotOffset + BitVec.ofNat 64 off, wid⟩ := by
    have validIndex : (index s).toNat < (count s).toNat := by
      by_cases present : (index s).toNat < (count s).toNat
      · exact present
      · exfalso
        apply pathValid
        change (input s).path = .outOfTable
        unfold Input.path path
        change (if (index s).toNat < (count s).toNat then _ else _) = _
        simp [present]
    have extent : k.slotOffset.toNat + 352 ≤ stateSize s :=
      size ▸ (selected_fits layout (index s) validIndex).2.1
    rw [BitVec.add_assoc, ← (show BitVec.ofNat 64 k.slotOffset.toNat = k.slotOffset from BitVec.ofNat_toNat ..), ← BitVec.ofNat_add]
    exact offset_fits k.state (stateSize s) (k.slotOffset.toNat + off) wid valid (by omega) pos
  intro step mem
  constructor
  · intro event membership
    have extent : codeExtent os.profile = 63 := by cases os <;> rfl
    rw [extent]
    exact fetchBounded os k.entry step.1 e.codeExtent event membership
  · intro event access
    exact dataBounded os k _ event (refFits 4 4 (by decide) (by decide))
      (refFits 2 2 (by decide) (by decide))
      (offset_fits k.state (stateSize s) 936 8 valid header (by decide))
      (offset_fits k.state (stateSize s) 928 8 valid (by omega) (by decide))
      (fun h => slotFits h 4 4 (by decide) (by decide))
      (fun h => by simpa using slotFits h 0 2 (by decide) (by decide)) step mem access

private theorem baseline (os : OS) : Equal (registered os).Requirements := by
  apply equal_from_fetched (registered os)
  · intro load s entry
    obtain ⟨entry⟩ := entry
    exact replay os load s entry
  · intro load s left right a b h₁ h₂
    exact unique h₁.2 h₂.2 (h₁.1.trans h₂.1.symm)
  · intro load s entry
    obtain ⟨entry⟩ := entry
    exact bounded os load s entry

theorem linux_equal : LinuxExpected := baseline .linux
theorem windows_equal : WindowsExpected := baseline .windows
theorem macos_equal : MacosExpected := baseline .macos

end Quic.RefStream.X86_64

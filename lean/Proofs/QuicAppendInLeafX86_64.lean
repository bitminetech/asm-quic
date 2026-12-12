import Expected.QuicAppendInLeafX86_64
import Proofs.QuicAppendInLeafBaseline
import X86.Theorems
import Std.Tactic.BVDecide

namespace Quic.AppendIn.Leaf.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

private def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

private def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

private theorem offsetFits (i : Fin encodings.length) : offset i < 68 :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j < 68) i

private theorem tableBound (i : Fin encodings.length) :
    offset i + width (offset i) ≤ image.length :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j + width (offset j) ≤ image.length) i

private theorem tableDecoded (i : Fin encodings.length) :
    decoder ((List.range (width (offset i))).map (fun j => image[offset i + j]!)) = some (inst i) :=
  (by decide +kernel : ∀ j : Fin encodings.length,
    decoder ((List.range (width (offset j))).map (fun k => image[offset j + k]!)) = some (inst j)) i

private theorem fetchImage (base : Val) (s : State) (i : Fin encodings.length)
    (img : Image base s) (pc : s.cpu.rip = atOffset base (offset i)) :
    fetch base s.cpu = some (inst i) := by
  have ptr : s.cpu.rip - base = BitVec.ofNat 64 (offset i) := by
    rw [pc]
    unfold atOffset
    bv_omega
  unfold fetch
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := offsetFits i; omega)]
  have same : (List.range (width (offset i))).map
      (fun j => UInt8.ofBitVec (s.cpu.mem.read (atOffset s.cpu.rip j))) =
      (List.range (width (offset i))).map (fun j => image[offset i + j]!) := by
    apply List.map_congr_left
    intro j hj
    have mem := tableBound i
    have jBound := List.mem_range.mp hj
    rw [pc]
    have sum : atOffset (atOffset base (offset i)) j = atOffset base (offset i + j) := by
      simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]
    rw [sum, (img _ (by omega)).1]
  rw [same]
  exact tableDecoded i


private theorem tableLengths (i : Fin encodings.length) : width (offset i) = (inst i).len :=
  (by decide +kernel : ∀ j : Fin encodings.length, width (offset j) = (inst j).len) i

theorem deterministic (a : Steps base resume s xs t) (b : Steps base resume s ys u) :
    xs = ys ∧ t = u := by
  induction a generalizing ys u with
  | returned _ reached _ =>
    cases b with
    | returned => exact ⟨rfl, rfl⟩
    | step h => exact (h reached).elim
  | step h _ fetched _ _ ih =>
    cases b with
    | returned _ reached _ => exact (h reached).elim
    | step _ _ fetched' _ rest =>
      cases Option.some.inj (fetched.symm.trans fetched')
      rcases ih rest with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

set_option linter.unusedSimpArgs false

private theorem qMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem cmp64 (x y : Val) (f : Flags) :
    (Flags.sub .q x y f).zf = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Flags.subCF, Value.isZero, Value.trunc, Size.mask, qMask]
  bv_omega

private theorem branch (s : Cpu) (len : Nat) (c : Cc) (d : Val)
    (live : s.ms = none) (canon : canonical (atOffset s.rip len + d) = true) :
    X86.step ⟨.jcc c d, len⟩ s =
      {s with rip := if c.eval s.flags then atOffset s.rip len + d else atOffset s.rip len} := by
  cases h : c.eval s.flags <;>
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, atOffset,
      Cpu.setRipChecked, Cpu.setRip, h, canon, atOffset] at *

def plain (base : Val) (off len : Nat) : Access := ⟨atOffset base off, len, none, none⟩
def readAt (base : Val) (off len : Nat) (a : Val) (w : Nat) : Access :=
  ⟨atOffset base off, len, some (a,w), none⟩
def writeAt (base : Val) (off len : Nat) (a : Val) (w : Nat) : Access :=
  ⟨atOffset base off, len, none, some (a,w)⟩

inductive Segment (base resume : Val) : State → List Access → State → Prop where
  | atEnd (s : State) : Segment base resume s [] s
  | advance {s t : State} {i : Instr} {rest : List Access} :
      s.cpu.rip ≠ resume → s.cpu.ms = none → fetch base s.cpu = some i →
      (∀ j < i.len, s.executable (atOffset s.cpu.rip j)) →
      Segment base resume {s with cpu := X86.step i s.cpu} rest t →
      Segment base resume s (observe i s.cpu :: rest) t

theorem Segment.appendTo (a : Segment base resume s es t) (b : Steps base resume t fs u) :
    Steps base resume s (es ++ fs) u := by
  induction a with
  | atEnd => exact b
  | advance away live fetched exec _ ih => exact .step away live fetched exec (ih b)

theorem Segment.join (a : Segment base resume s es t) (b : Segment base resume t fs u) :
    Segment base resume s (es ++ fs) u := by
  induction a with
  | atEnd => exact b
  | advance away live fetched exec _ ih => exact .advance away live fetched exec (ih b)

private theorem advance (i : Fin encodings.length) (img : Image base s)
    (pc : s.cpu.rip = atOffset base (offset i)) (away : atOffset base (offset i) ≠ resume)
    (live : s.cpu.ms = none) (executed : X86.step (inst i) s.cpu = next)
    (seen : observe (inst i) s.cpu = e)
    (tail : Segment base resume {s with cpu := next} es t) :
    Segment base resume s (e :: es) t := by
  rw [← seen]
  apply Segment.advance (pc ▸ away) live (fetchImage base s i img pc)
  · intro j hj
    rw [pc, offset_add]
    have bound := tableBound i
    rw [← tableLengths i] at hj
    exact (img _ (by omega)).2
  · rwa [executed]

theorem stepReturn (i : Fin encodings.length) (img : Image base s)
    (pc : s.cpu.rip = atOffset base (offset i)) (away : atOffset base (offset i) ≠ resume)
    (live : s.cpu.ms = none) (executed : X86.step (inst i) s.cpu = next)
    (seen : observe (inst i) s.cpu = e)
    (ret : next.rip = resume) (nextLive : next.ms = none) :
    Steps base resume s [e] {s with cpu := next} :=
  Segment.appendTo (advance i img pc away live executed seen (.atEnd _)) (.returned _ ret nextLive)

private theorem offsetAdvance (base : Val) (i j : Nat) :
    atOffset base i + BitVec.ofNat 64 j = atOffset base (i+j) := by
  rw [← offset_add]
  rfl

def byteTrace (base src dst : Val) : List Access :=
  [readAt base 36 3 src 1, writeAt base 39 3 dst 1,
   plain base 42 4, plain base 46 4, plain base 50 4, plain base 54 2]

def byteValue (s : Cpu) : Val := (s.mem.read s.regs.rsi).zeroExtend 64

def readByte (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := Value.writeView .b s.regs.r11 (byteValue s)}
          rip := atOffset base 39}

def copiedByte (base : Val) (s : Cpu) : Cpu :=
  {readByte base s with mem := s.mem.write s.regs.r10 (s.mem.read s.regs.rsi)
                        rip := atOffset base 42}

def afterByte (base : Val) (s : Cpu) : Cpu :=
  let u := copiedByte base s
  let source := s.regs.rsi + 1
  let dest := s.regs.r10 + 1
  let remaining := s.regs.rcx - 1
  let flags₁ := Flags.add .q s.regs.rsi 1 s.flags
  let flags₂ := Flags.add .q s.regs.r10 1 flags₁
  let flags₃ := Flags.sub .q s.regs.rcx 1 flags₂
  {u with regs := {u.regs with rsi := source, r10 := dest, rcx := remaining}
          flags := flags₃
          rip := atOffset base (if s.regs.rcx = 1 then 56 else 36)}

theorem preserveImage (img : Image base s)
    (apart : ∀ i < image.length, address ≠ atOffset base i) (b : Byte) :
    Image base {s with cpu := {s.cpu with mem := s.cpu.mem.write address b}} := by
  intro i hi
  have old := img i hi
  exact ⟨by simpa [Mem.read, Mem.write, (Ne.symm (apart i hi)), apart i hi] using old.1, old.2⟩

private theorem loadByteStep (base : Val) (s : Cpu)
    (live : s.ms = none) (rip : s.rip = atOffset base 36) :
    X86.step (inst ⟨11, by decide⟩) s = readByte base s := by
  simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Mem.readSize, Mem.readN,
    readByte, byteValue, rip, offsetAdvance]

private theorem storeByteStep (base : Val) (s : Cpu) (live : s.ms = none) :
    X86.step (inst ⟨12, by decide⟩) (readByte base s) = copiedByte base s := by
  simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Mem.writeSize,
    Mem.writeN, readByte, copiedByte, byteValue, offsetAdvance, Cpu.getReg]
  have keep (b : Byte) : b &&& 255#8 &&& 255#8 = b := by bv_decide
  rw [keep]

private theorem addSrcStep (base : Val) (s : Cpu) (live : s.ms = none) :
    X86.step (inst ⟨13, by decide⟩) (copiedByte base s) =
      {copiedByte base s with
        regs := {(copiedByte base s).regs with rsi := s.regs.rsi + 1}
        flags := Flags.add .q s.regs.rsi 1 s.flags
        rip := atOffset base 46} := by
  simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.getReg,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, Flags.add, Flags.fromResult,
    Flags.addResult, copiedByte, readByte, offsetAdvance]
  try rfl

theorem byteStep (rip : s.cpu.rip = atOffset base 36)
    (away : ∀ i < 68, atOffset base i ≠ resume)
    (img : Image base s) (live : s.cpu.ms = none)
    (branchCanonical : canonical (atOffset base 36) = true)
    (apart : ∀ i < image.length, s.cpu.regs.r10 ≠ atOffset base i) :
    Segment base resume s (byteTrace base s.cpu.regs.rsi s.cpu.regs.r10)
      {s with cpu := afterByte base s.cpu} := by
  let v := s.cpu
  let a := readByte base v
  let b := copiedByte base v
  let c : Cpu := {b with regs := {b.regs with rsi := v.regs.rsi + 1}
                         flags := Flags.add .q v.regs.rsi 1 v.flags, rip := atOffset base 46}
  let d : Cpu := {c with regs := {c.regs with r10 := v.regs.r10 + 1}
                         flags := Flags.add .q v.regs.r10 1 c.flags, rip := atOffset base 50}
  let f : Cpu := {d with regs := {d.regs with rcx := v.regs.rcx - 1}
                         flags := Flags.sub .q v.regs.rcx 1 d.flags, rip := atOffset base 54}
  have op₁ : X86.step (inst ⟨11, by decide⟩) v = a := loadByteStep base v live rip
  have op₂ : X86.step (inst ⟨12, by decide⟩) a = b := storeByteStep base v live
  have op₃ : X86.step (inst ⟨13, by decide⟩) b = c := addSrcStep base v live
  have op₄ : X86.step (inst ⟨14, by decide⟩) c = d := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.getReg,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, d, c, b, v,
      copiedByte, readByte, offsetAdvance, Flags.addResult, Flags.subResult]
  have op₅ : X86.step (inst ⟨15, by decide⟩) d = f := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.getReg,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, f, d, c, b, v,
      copiedByte, readByte, offsetAdvance, Flags.addResult, Flags.subResult]
  have target : atOffset f.rip 2 + (-20 : Val) = atOffset base 36 := by
    change atOffset (atOffset base 54) 2 + (-20 : Val) = atOffset base 36
    unfold atOffset
    bv_omega
  have op₆ : X86.step (inst ⟨16, by decide⟩) f = afterByte base v := by
    change X86.step ⟨.jcc .ne (-20), 2⟩ f = _
    rw [branch f 2 .ne (-20) live (target ▸ branchCanonical), target]
    have z : f.flags.zf = (v.regs.rcx == 1) := cmp64 _ _ _
    simp only [Cc.eval, z, Bool.not_eq_true', beq_iff_eq, atOffset]
    by_cases h : s.cpu.regs.rcx = 1#64 <;>
      simp [h, f, d, c, b, v, afterByte, copiedByte, readByte, atOffset, BitVec.add_assoc]
  have imgB : Image base {s with cpu := b} := preserveImage img apart _
  unfold byteTrace
  refine advance ⟨11, by decide⟩ img rip (away 36 (by decide)) live op₁ ?_ ?_
  · simp [observe, inst, encodings, Ea.addr, Ea.offset, readAt, rip, Regs.get]
  · refine advance (s := {s with cpu := a}) ⟨12, by decide⟩ img rfl (away 39 (by decide)) live op₂ ?_ ?_
    · simp [observe, inst, encodings, Ea.addr, Ea.offset, writeAt, a, readByte, v, Regs.get]
    · exact advance (s := {s with cpu := b}) ⟨13, by decide⟩ imgB rfl (away 42 (by decide)) live op₃ rfl <|
        advance (s := {s with cpu := c}) ⟨14, by decide⟩ imgB rfl (away 46 (by decide)) live op₄ rfl <|
        advance (s := {s with cpu := d}) ⟨15, by decide⟩ imgB rfl (away 50 (by decide)) live op₅ rfl <|
        advance (s := {s with cpu := f}) ⟨16, by decide⟩ imgB rfl (away 54 (by decide)) live op₆ rfl <|
        .atEnd _

def withoutCaller (s t : Cpu) : Cpu :=
  {t with
    regs := {t.regs with
      rax := s.regs.rax, rcx := s.regs.rcx, rsi := s.regs.rsi, r8 := s.regs.r8
      r9 := s.regs.r9, r10 := s.regs.r10, r11 := s.regs.r11, rsp := s.regs.rsp}
    rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}

def CoreFrame (s t : Cpu) : Prop := withoutCaller s t = s ∧ t.flags.df = s.flags.df

theorem CoreFrame.refl (s : Cpu) : CoreFrame s s := ⟨by cases s; rfl, rfl⟩

theorem CoreFrame.trans {s t u : Cpu} (a : CoreFrame s t) (b : CoreFrame t u) : CoreFrame s u :=
  ⟨(congrArg (withoutCaller s) b.1).trans a.1, b.2.trans a.2⟩

theorem byteFrame (base : Val) (s : Cpu) : CoreFrame s (afterByte base s) :=
  ⟨rfl, rfl⟩

def usedWord (s : Cpu) := s.mem.readSize .q s.regs.rdi
def countWord (s : Cpu) := s.mem.readSize .q s.regs.rdx

def afterHeaders (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rax := usedWord s, rcx := countWord s, r8 := 7440 - usedWord s}
    flags := Flags.sub .q 7440 (usedWord s) s.flags
    rip := atOffset base 15}

def headersTrace (base : Val) (s : Cpu) : List Access :=
  [readAt base 0 3 s.regs.rdi 8, readAt base 3 3 s.regs.rdx 8, plain base 6 6, plain base 12 3]

theorem readHeaders (rip : s.cpu.rip = atOffset base 0)
    (away : ∀ i < 68, atOffset base i ≠ resume)
    (img : Image base s) (live : s.cpu.ms = none) :
    Segment base resume s (headersTrace base s.cpu) {s with cpu := afterHeaders base s.cpu} := by
  let v := s.cpu
  let a : Cpu := {v with regs := {v.regs with rax := usedWord v}, rip := atOffset base 3}
  let b : Cpu := {a with regs := {a.regs with rcx := countWord v}, rip := atOffset base 6}
  let c : Cpu := {b with regs := {b.regs with r8 := 7440}, rip := atOffset base 12}
  have p₀ : X86.step (inst ⟨0, by decide⟩) v = a := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, qMask, a, v, usedWord, rip, offsetAdvance]
  have p₁ : X86.step (inst ⟨1, by decide⟩) a = b := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, qMask, a, b, v, countWord, offsetAdvance]
  have p₂ : X86.step (inst ⟨2, by decide⟩) b = c := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Size.mask, a, b, c, v, offsetAdvance]
  have p₃ : X86.step (inst ⟨3, by decide⟩) c = afterHeaders base v := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.getReg, Cpu.setFlags,
      Regs.get, Regs.set, Flags.subResult, Value.trunc, Value.writeView, Size.mask, qMask,
      a, b, c, v, afterHeaders, offsetAdvance]
  unfold headersTrace
  refine advance ⟨0, by decide⟩ img rip (away 0 (by decide)) live p₀ ?_ ?_
  · simp [observe, inst, encodings, readAt, rip, Ea.addr, Ea.offset, Regs.get]
  · refine advance (s := {s with cpu := a}) ⟨1, by decide⟩ img rfl (away 3 (by decide)) live p₁ ?_ ?_
    · simp [observe, inst, encodings, readAt, a, v, Ea.addr, Ea.offset, Regs.get]
    · exact advance (s := {s with cpu := b}) ⟨2, by decide⟩ img rfl (away 6 (by decide)) live p₂ rfl <|
        advance (s := {s with cpu := c}) ⟨3, by decide⟩ img rfl (away 12 (by decide)) live p₃ rfl <|
        .atEnd _

private theorem borrow64 (x y : Val) (f : Flags) : (Flags.sub .q x y f).cf = decide (x < y) := by
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Flags.subCF, Value.uval, Value.trunc, Size.mask, qMask]
  rfl

def afterChecks (base : Val) (s : Cpu) : Cpu :=
  let a := afterHeaders base s
  let room := 7440#64 - usedWord s
  if 7440#64 < usedWord s then {a with rip := atOffset base 62}
  else
    {a with flags := Flags.sub .q room (countWord s) a.flags
            rip := atOffset base (if room < countWord s then 62 else 22)}

def checksTrace (base : Val) (s : Cpu) : List Access :=
  if 7440#64 < usedWord s then [plain base 15 2]
  else [plain base 15 2, plain base 17 3, plain base 20 2]

theorem checkCapacity (s : State) (away : ∀ i < 68, atOffset base i ≠ resume)
    (img : Image base s) (live : s.cpu.ms = none) (branchCanonical : canonical (atOffset base 62) = true) :
    Segment base resume {s with cpu := afterHeaders base s.cpu} (checksTrace base s.cpu)
      {s with cpu := afterChecks base s.cpu} := by
  let v := s.cpu
  let a := afterHeaders base v
  let b : Cpu := {a with rip := atOffset base 17}
  let c : Cpu := {b with flags := Flags.sub .q (7440 - usedWord v) (countWord v) a.flags
                         rip := atOffset base 20}
  have target₁ : atOffset a.rip 2 + (45 : Val) = atOffset base 62 := by
    change atOffset (atOffset base 15) 2 + 45 = atOffset base 62
    unfold atOffset
    bv_omega
  have target₂ : atOffset c.rip 2 + (40 : Val) = atOffset base 62 := by
    change atOffset (atOffset base 20) 2 + 40 = atOffset base 62
    unfold atOffset
    bv_omega
  have p₁ : X86.step (inst ⟨4, by decide⟩) a =
      {a with rip := atOffset base (if 7440#64 < usedWord v then 62 else 17)} := by
    change X86.step ⟨.jcc .b 45, 2⟩ a = _
    rw [branch a 2 .b 45 live (target₁ ▸ branchCanonical), target₁]
    have cf : a.flags.cf = decide (7440#64 < usedWord v) := borrow64 _ _ _
    simp only [Cc.eval, cf, decide_eq_true_eq]
    by_cases h : 7440#64 < usedWord v <;> simp only [h, if_true, if_false, a, afterHeaders, offsetAdvance, offset_add]
  by_cases old : 7440#64 < usedWord s.cpu
  · rw [if_pos old] at p₁
    simp only [checksTrace, afterChecks, if_pos old]
    exact advance (s := {s with cpu := a}) ⟨4, by decide⟩ img rfl (away 15 (by decide)) live p₁ rfl (.atEnd _)
  · rw [if_neg old] at p₁
    have p₂ : X86.step (inst ⟨5, by decide⟩) b = c := by
      simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Cpu.readOperand, Cpu.setRip, Cpu.getReg, Cpu.setFlags, Regs.get, Value.trunc, Size.mask, qMask,
        a, b, c, v, afterHeaders, offsetAdvance]
    have p₃ : X86.step (inst ⟨6, by decide⟩) c = afterChecks base v := by
      change X86.step ⟨.jcc .b 40, 2⟩ c = _
      rw [branch c 2 .b 40 live (target₂ ▸ branchCanonical), target₂]
      have cf : c.flags.cf = decide (7440#64 - usedWord v < countWord v) := borrow64 _ _ _
      simp only [Cc.eval, cf, decide_eq_true_eq, afterChecks, if_neg (show ¬7440#64 < usedWord v from old)]
      by_cases h : 7440#64 - usedWord v < countWord v <;>
        simp only [h, if_true, if_false, c, b, a, offsetAdvance, offset_add] <;> rfl
    simp only [checksTrace, if_neg old]
    exact advance (s := {s with cpu := a}) ⟨4, by decide⟩ img rfl (away 15 (by decide)) live p₁ rfl <|
      advance (s := {s with cpu := b}) ⟨5, by decide⟩ img rfl (away 17 (by decide)) live p₂ rfl <|
      advance (s := {s with cpu := c}) ⟨6, by decide⟩ img rfl (away 20 (by decide)) live p₃ rfl <|
      .atEnd _

def setupSum (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := s.regs.rax + s.regs.rcx}, rip := atOffset base 26}

def setupCursor (base : Val) (s : Cpu) : Cpu :=
  let a := setupSum base s
  {a with regs := {a.regs with r10 := s.regs.rdi + s.regs.rax + 8}, rip := atOffset base 31}

def setupTest (base : Val) (s : Cpu) : Cpu :=
  let a := setupCursor base s
  {a.undefBit.2 with flags := Flags.logic .q s.regs.rcx a.undefBit.1 s.flags,
                     rip := atOffset base 34}

def afterSetup (base : Val) (s : Cpu) : Cpu :=
  {setupTest base s with rip := atOffset base (if s.regs.rcx = 0 then 56 else 36)}

theorem setupStep (s : State) (rip : s.cpu.rip = atOffset base 22)
    (away : ∀ i < 68, atOffset base i ≠ resume)
    (img : Image base s) (live : s.cpu.ms = none)
    (branchCanonical : canonical (atOffset base 56) = true) :
    Segment base resume s [plain base 22 4, plain base 26 5, plain base 31 3, plain base 34 2]
      {s with cpu := afterSetup base s.cpu} := by
  let a := setupSum base s.cpu
  let b := setupCursor base s.cpu
  let c := setupTest base s.cpu
  have p₀ : X86.step (inst ⟨7, by decide⟩) s.cpu = a := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Ea.offset, Value.trunc, Value.writeView, Size.mask, qMask, Scale.toVal, a,
      setupSum, rip, offsetAdvance]
  have p₁ : X86.step (inst ⟨8, by decide⟩) a = b := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setReg, Cpu.setRip,
      Regs.get, Regs.set, Ea.offset, Value.trunc, Value.writeView, Size.mask, qMask, Scale.toVal, a, b,
      setupSum, setupCursor, offsetAdvance]
  have p₂ : X86.step (inst ⟨9, by decide⟩) b = c := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Regs.get, Value.trunc, Size.mask, qMask, Cpu.setFlags,
      Cpu.setRip, Cpu.undefBit, b, c, setupTest, setupCursor, setupSum, offsetAdvance]
  have target : atOffset c.rip 2 + (20 : Val) = atOffset base 56 := by
    change atOffset (atOffset base 34) 2 + 20 = atOffset base 56
    unfold atOffset
    bv_omega
  have p₃ : X86.step (inst ⟨10, by decide⟩) c = afterSetup base s.cpu := by
    change X86.step ⟨.jcc .e 20, 2⟩ c = _
    rw [branch c 2 .e 20 live (target ▸ branchCanonical), target]
    have z : c.flags.zf = (s.cpu.regs.rcx == 0) := by
      simp [c, setupTest, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, qMask]
    simp only [Cc.eval, z, beq_iff_eq, afterSetup]
    by_cases h : s.cpu.regs.rcx = 0#64 <;> simp [h, c, setupTest, offset_add]
  exact advance ⟨7, by decide⟩ img rip (away 22 (by decide)) live p₀ (by simp [observe, inst, encodings, plain, rip]) <|
    advance (s := {s with cpu := a}) ⟨8, by decide⟩ img rfl (away 26 (by decide)) live p₁ rfl <|
    advance (s := {s with cpu := b}) ⟨9, by decide⟩ img rfl (away 31 (by decide)) live p₂ rfl <|
    advance (s := {s with cpu := c}) ⟨10, by decide⟩ img rfl (away 34 (by decide)) live p₃ rfl <|
    .atEnd _

def published (base : Val) (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rdi s.regs.r9, rip := atOffset base 59}

def cleared (base : Val) (s : Cpu) : Cpu :=
  {s.undefBit.2 with
    regs := {s.regs with rax := 0}
    flags := Flags.logic .d 0 s.undefBit.1 s.flags
    rip := atOffset base 61}

def rejected (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 1}, rip := atOffset base 67}

def retired (resume : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := atOffset s.regs.rsp 8}, rip := resume}

theorem publishStep (s : State) (pc : s.cpu.rip = atOffset base 56)
    (away : atOffset base 56 ≠ resume) (img : Image base s) (live : s.cpu.ms = none) :
    Segment base resume s [writeAt base 56 3 s.cpu.regs.rdi 8] {s with cpu := published base s.cpu} := by
  have op : X86.step (inst ⟨17, by decide⟩) s.cpu = published base s.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, Regs.get,
      Ea.addr, Ea.offset, Value.trunc, Size.mask, qMask, published, pc, offsetAdvance]
  exact advance ⟨17, by decide⟩ img pc away live op
    (by simp [observe, inst, encodings, writeAt, pc, Ea.addr, Ea.offset, Regs.get]) (.atEnd _)

private theorem retOp (s : Cpu) (live : s.ms = none)
    (canon : canonical resume = true) (link : s.mem.readSize .q s.regs.rsp = resume) :
    X86.step ⟨.ret, 1⟩ s = retired resume s := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView, retired, link, canon, atOffset]
  try rfl

theorem successTail (s : State) (pc : s.cpu.rip = atOffset base 59)
    (away : ∀ i < 68, atOffset base i ≠ resume) (img : Image base s) (live : s.cpu.ms = none)
    (canon : canonical resume = true) (link : s.cpu.mem.readSize .q s.cpu.regs.rsp = resume) :
    Steps base resume s [plain base 59 2, readAt base 61 1 s.cpu.regs.rsp 8]
      {s with cpu := retired resume (cleared base s.cpu)} := by
  let a : State := {s with cpu := cleared base s.cpu}
  have op : X86.step (inst ⟨18, by decide⟩) s.cpu = a.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, cleared, pc, a, Cpu.undefBit, offsetAdvance]
  have rest := stepReturn (s := a) ⟨19, by decide⟩ img rfl (away 61 (by decide)) live
    (retOp a.cpu live canon link) (e := readAt base 61 1 s.cpu.regs.rsp 8) rfl rfl live
  exact (advance ⟨18, by decide⟩ img pc (away 59 (by decide)) live op
    (by simp [observe, inst, encodings, plain, pc]) (.atEnd _)).appendTo rest

theorem rejectTail (s : State) (pc : s.cpu.rip = atOffset base 62)
    (away : ∀ i < 68, atOffset base i ≠ resume) (img : Image base s) (live : s.cpu.ms = none)
    (canon : canonical resume = true) (link : s.cpu.mem.readSize .q s.cpu.regs.rsp = resume) :
    Steps base resume s [plain base 62 5, readAt base 67 1 s.cpu.regs.rsp 8]
      {s with cpu := retired resume (rejected base s.cpu)} := by
  let a : State := {s with cpu := rejected base s.cpu}
  have op : X86.step (inst ⟨20, by decide⟩) s.cpu = a.cpu := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, rejected, pc, a, offsetAdvance]
  have rest := stepReturn (s := a) ⟨21, by decide⟩ img rfl (away 67 (by decide)) live
    (retOp a.cpu live canon link) (e := readAt base 67 1 s.cpu.regs.rsp 8) rfl rfl live
  exact (advance ⟨20, by decide⟩ img pc (away 62 (by decide)) live op
    (by simp [observe, inst, encodings, plain, pc]) (.atEnd _)).appendTo rest

end Quic.AppendIn.Leaf.X86_64

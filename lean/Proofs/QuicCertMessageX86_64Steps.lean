import Expected.QuicCertMessageX86_64
import Proofs.QuicCertMessageBaseline
import X86.Theorems
import Std.Tactic.BVDecide

namespace Quic.CertMessage.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

private theorem offsetFits (i : Fin encodings.length) : offset i < 173 :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j < 173) i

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

theorem qMask (a : Val) : a &&& 18446744073709551615#64 = a := BitVec.and_allOnes

private theorem cmp64 (x y : Val) (f : Flags) :
    (Flags.sub .q x y f).zf = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Flags.subCF, Value.isZero, Value.trunc, Size.mask, qMask]
  bv_omega

theorem branch (s : Cpu) (len : Nat) (c : Cc) (d : Val)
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

theorem advance (i : Fin encodings.length) (img : Image base s)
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

theorem offsetAdvance (base : Val) (i j : Nat) :
    atOffset base i + BitVec.ofNat 64 j = atOffset base (i+j) := by
  rw [← offset_add]
  rfl

def byteTrace (base src dst : Val) : List Access :=
  [readAt base 131 3 src 1, writeAt base 134 3 dst 1,
   plain base 137 3, plain base 140 3, plain base 143 3, plain base 146 2]

def byteValue (s : Cpu) : Val := (s.mem.read s.regs.rdi).zeroExtend 64

def readByte (base : Val) (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := Value.writeView .b s.regs.r8 (byteValue s)}
          rip := atOffset base 134}

def copiedByte (base : Val) (s : Cpu) : Cpu :=
  {readByte base s with mem := s.mem.write s.regs.rdx (s.mem.read s.regs.rdi)
                        rip := atOffset base 137}

def afterByte (base : Val) (s : Cpu) : Cpu :=
  let u := copiedByte base s
  let source := s.regs.rdi + 1
  let dest := s.regs.rdx + 1
  let remaining := s.regs.rax - 1
  let flags₁ := Flags.inc .q s.regs.rdi s.flags
  let flags₂ := Flags.inc .q s.regs.rdx flags₁
  let flags₃ := Flags.dec .q s.regs.rax flags₂
  {u with regs := {u.regs with rdi := source, rdx := dest, rax := remaining}
          flags := flags₃
          rip := atOffset base (if s.regs.rax = 1 then 148 else 131)}

theorem preserveImage (img : Image base s)
    (apart : ∀ i < image.length, address ≠ atOffset base i) (b : Byte) :
    Image base {s with cpu := {s.cpu with mem := s.cpu.mem.write address b}} := by
  intro i hi
  have old := img i hi
  exact ⟨by simpa [Mem.read, Mem.write, (Ne.symm (apart i hi)), apart i hi] using old.1, old.2⟩

private theorem loadByteStep (base : Val) (s : Cpu)
    (live : s.ms = none) (rip : s.rip = atOffset base 131) :
    X86.step (inst ⟨34, by decide⟩) s = readByte base s := by
  simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Mem.readSize, Mem.readN,
    readByte, byteValue, rip, offsetAdvance]

private theorem storeByteStep (base : Val) (s : Cpu) (live : s.ms = none) :
    X86.step (inst ⟨35, by decide⟩) (readByte base s) = copiedByte base s := by
  simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.trunc, Value.writeView, Size.mask, Mem.writeSize,
    Mem.writeN, readByte, copiedByte, byteValue, offsetAdvance, Cpu.getReg]
  have keep (b : Byte) : b &&& 255#8 &&& 255#8 = b := by bv_decide
  rw [keep]

private theorem addSrcStep (base : Val) (s : Cpu) (live : s.ms = none) :
    X86.step (inst ⟨36, by decide⟩) (copiedByte base s) =
      {copiedByte base s with
        regs := {(copiedByte base s).regs with rdi := s.regs.rdi + 1}
        flags := Flags.inc .q s.regs.rdi s.flags
        rip := atOffset base 140} := by
  simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.getReg,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, Flags.add, Flags.fromResult,
    Flags.addResult, Flags.inc, copiedByte, readByte, offsetAdvance]
  try rfl

theorem byteStep (rip : s.cpu.rip = atOffset base 131)
    (away : ∀ i < 173, atOffset base i ≠ resume)
    (img : Image base s) (live : s.cpu.ms = none)
    (branchCanonical : canonical (atOffset base 131) = true)
    (apart : ∀ i < image.length, s.cpu.regs.rdx ≠ atOffset base i) :
    Segment base resume s (byteTrace base s.cpu.regs.rdi s.cpu.regs.rdx)
      {s with cpu := afterByte base s.cpu} := by
  let v := s.cpu
  let a := readByte base v
  let b := copiedByte base v
  let c : Cpu := {b with regs := {b.regs with rdi := v.regs.rdi + 1}
                         flags := Flags.inc .q v.regs.rdi v.flags, rip := atOffset base 140}
  let d : Cpu := {c with regs := {c.regs with rdx := v.regs.rdx + 1}
                         flags := Flags.inc .q v.regs.rdx c.flags, rip := atOffset base 143}
  let f : Cpu := {d with regs := {d.regs with rax := v.regs.rax - 1}
                         flags := Flags.dec .q v.regs.rax d.flags, rip := atOffset base 146}
  have op₁ : X86.step (inst ⟨34, by decide⟩) v = a := loadByteStep base v live rip
  have op₂ : X86.step (inst ⟨35, by decide⟩) a = b := storeByteStep base v live
  have op₃ : X86.step (inst ⟨36, by decide⟩) b = c := addSrcStep base v live
  have op₄ : X86.step (inst ⟨37, by decide⟩) c = d := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.getReg,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, d, c, b, v,
      copiedByte, readByte, offsetAdvance, Flags.addResult, Flags.subResult, Flags.inc, Flags.dec]
  have op₅ : X86.step (inst ⟨38, by decide⟩) d = f := by
    simp [inst, encodings, X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.getReg,
      Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, qMask, f, d, c, b, v,
      copiedByte, readByte, offsetAdvance, Flags.addResult, Flags.subResult, Flags.inc, Flags.dec]
  have target : atOffset f.rip 2 + (-17 : Val) = atOffset base 131 := by
    change atOffset (atOffset base 146) 2 + (-17 : Val) = atOffset base 131
    unfold atOffset
    bv_omega
  have op₆ : X86.step (inst ⟨39, by decide⟩) f = afterByte base v := by
    change X86.step ⟨.jcc .ne (-17), 2⟩ f = _
    rw [branch f 2 .ne (-17) live (target ▸ branchCanonical), target]
    have z : f.flags.zf = (v.regs.rax == 1) := by
      exact cmp64 _ _ _
    simp only [Cc.eval, z, Bool.not_eq_true', beq_iff_eq, atOffset]
    by_cases h : s.cpu.regs.rax = 1#64 <;>
      simp [h, f, d, c, b, v, afterByte, copiedByte, readByte, atOffset, BitVec.add_assoc]
  have imgB : Image base {s with cpu := b} := preserveImage img apart _
  unfold byteTrace
  refine advance ⟨34, by decide⟩ img rip (away 131 (by decide)) live op₁ ?_ ?_
  · simp [observe, inst, encodings, Ea.addr, Ea.offset, readAt, rip, Regs.get]
  · refine advance (s := {s with cpu := a}) ⟨35, by decide⟩ img rfl (away 134 (by decide)) live op₂ ?_ ?_
    · simp [observe, inst, encodings, Ea.addr, Ea.offset, writeAt, a, readByte, v, Regs.get]
    · exact advance (s := {s with cpu := b}) ⟨36, by decide⟩ imgB rfl (away 137 (by decide)) live op₃ rfl <|
        advance (s := {s with cpu := c}) ⟨37, by decide⟩ imgB rfl (away 140 (by decide)) live op₄ rfl <|
        advance (s := {s with cpu := d}) ⟨38, by decide⟩ imgB rfl (away 143 (by decide)) live op₅ rfl <|
        advance (s := {s with cpu := f}) ⟨39, by decide⟩ imgB rfl (away 146 (by decide)) live op₆ rfl <|
        .atEnd _

def withoutCaller (s t : Cpu) : Cpu :=
  {t with
    regs := {t.regs with
      rax := s.regs.rax, rdi := s.regs.rdi, rdx := s.regs.rdx, r8 := s.regs.r8
      r9 := s.regs.r9, r10 := s.regs.r10, rsp := s.regs.rsp}
    rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle}

def CoreFrame (s t : Cpu) : Prop := withoutCaller s t = s ∧ t.flags.df = s.flags.df

theorem CoreFrame.refl (s : Cpu) : CoreFrame s s := ⟨by cases s; rfl, rfl⟩

theorem CoreFrame.trans {s t u : Cpu} (a : CoreFrame s t) (b : CoreFrame t u) : CoreFrame s u :=
  ⟨(congrArg (withoutCaller s) b.1).trans a.1, b.2.trans a.2⟩

theorem byteFrame (base : Val) (s : Cpu) : CoreFrame s (afterByte base s) :=
  ⟨rfl, rfl⟩

end Quic.CertMessage.X86_64

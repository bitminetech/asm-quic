import Expected.QuicCvPutX86_64
import Proofs.QuicCvPutBaseline
import X86.Theorems
import Proofs.QuicCvPutX86_64Plan

namespace Quic.CvPut.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

def inst (i : Fin encodings.length) : Instr := encodings[i.val].2

def offset (i : Fin encodings.length) := offsets[i.val]'(by exact i.isLt)

private theorem offsetFits (i : Fin encodings.length) : offset i < 178 :=
  (by decide +kernel : ∀ j : Fin encodings.length, offset j < 178) i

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

theorem preserveImage (img : Image base s)
    (apart : ∀ i < image.length, address ≠ atOffset base i) (b : Byte) :
    Image base {s with cpu := {s.cpu with mem := s.cpu.mem.write address b}} := by
  intro i hi
  have old := img i hi
  exact ⟨by simpa [Mem.read, Mem.write, (Ne.symm (apart i hi)), apart i hi] using old.1, old.2⟩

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

end Quic.CvPut.X86_64

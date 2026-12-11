import Expected.QuicTPIntX86_64WidthFetch
import Proofs.QuicTPIntX86_64Prefix
import Proofs.QuicVlenX86_64

namespace Quic.TPInt.X86_64

open X86
open Quic.Vlen.X86_64 (instructions offsets fuel path pathState)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

private def WidthKeepsImage (i : Instr) : Prop :=
  ∀ base s, s.ms = none →
    apart base 53 s.regs.rsi 8 →
    let t := step i s
    t.regs.rsi = s.regs.rsi ∧ widthImage base t.mem = widthImage base s.mem

private theorem movStatus (v : Val) (n : Nat) :
    WidthKeepsImage ⟨.mov .d (.reg .rax) (.imm v),n⟩ := by
  intro base s live _
  have eff := Quic.Vlen.X86_64.mov_effect s live v n
  have foo := congrArg Regs.rsi eff.1
  exact ⟨foo, congrArg (widthImage base) eff.2.2.1⟩

private theorem cmpRead (v : Val) (n : Nat) :
    WidthKeepsImage ⟨.bin .cmp .q (.reg .rdx) (.imm v),n⟩ := by
  intro base s live _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.setFlags, Cpu.setRip]

private theorem carryBranch (v : Val) : WidthKeepsImage ⟨.jcc .b v,2⟩ := by
  intro base s live _
  simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked, Cpu.halt]
  repeat first | split | trivial

private theorem widthLoad :
    WidthKeepsImage ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi}),3⟩ := by
  intro base s live _
  have effect := Quic.Vlen.X86_64.load_effect s live
  have same := congrArg Regs.rsi effect.1
  exact ⟨same, congrArg (widthImage base) effect.2.2.1⟩

private theorem widthStore :
    WidthKeepsImage ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax),3⟩ := by
  intro base s live sep
  have effect := Quic.Vlen.X86_64.store_effect s live
  refine ⟨congrArg Regs.rsi effect.2.2.1, ?_⟩
  rw [effect.1]
  unfold widthImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact writeOutside _ _ _ _ 8 (sep i (List.mem_range.mp hi))

private theorem widthClear :
    WidthKeepsImage ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩ := by
  intro base s live _
  have effect := Quic.Vlen.X86_64.status_effect s live
  have same := congrArg Regs.rsi effect.1
  exact ⟨same, congrArg (widthImage base) effect.2.2.1⟩

private theorem widthRet : WidthKeepsImage ⟨.ret,1⟩ := by
  intro base s live _
  simp [step, Cpu.stopped, live, Cpu.readMem, Cpu.halt, Cpu.setReg, Regs.set]
  repeat first | split | trivial

private theorem indexCases (i : Nat) (h : i < 14) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega

private theorem widthKeep (i : Nat) (h : i < 14) : WidthKeepsImage instructions[i]! := by
  rcases indexCases i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact widthLoad
  · exact movStatus 1 5
  · exact cmpRead 64 4
  · exact carryBranch 33
  · exact movStatus 2 5
  · exact cmpRead 16384 7
  · exact carryBranch 19
  · exact movStatus 4 5
  · exact cmpRead 1073741824 7
  · exact carryBranch 5
  · exact movStatus 8 5
  · exact widthStore
  · exact widthClear
  · exact widthRet

private theorem decodeIndex (i : Nat) (h : i < 14) :
    Quic.Vlen.X86_64.decode (Quic.Vlen.X86_64.bytes.drop offsets[i]!) = some instructions[i]! ∧
    offsets[i]! < 2^64 := by
  rcases indexCases i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

theorem width_fetch_equal : WidthFetchExpected := by
  intro base s e image
  have codeValid := e.2.2.2.2.2.1
  have outValid := e.2.2.2.1
  have separated := e.2.2.2.2.2.2.2.1
  have apartOut : apart base 53 s.regs.rsi 8 := by
    intro i hi j hj eq
    have code := Quic.Vlen.X86_64.contains_offset _ codeValid i hi
    have output := Quic.Vlen.X86_64.contains_offset _ outValid j hj
    change (Quic.Vlen.X86_64.codeRegion base).Contains (address base i) at code
    change (Quic.Vlen.X86_64.outputRegion s).Contains (address s.regs.rsi j) at output
    rw [← eq] at output
    exact separated _ code output
  have inv (i : Nat) (h : i ≤ fuel s) :
      (pathState s i).regs.rsi = s.regs.rsi ∧ widthImage base (pathState s i).mem = Quic.Vlen.X86_64.bytes := by
    induction i with
    | zero => exact ⟨rfl,image⟩
    | succ i ih =>
      have lt : i < fuel s := by omega
      have ⟨ptr, mapped⟩ := ih (by omega)
      have ⟨_,live⟩ := Quic.Vlen.X86_64.path_pc base s e i lt
      have bound := Quic.Vlen.X86_64.path_index_bound s i lt
      have out : apart base 53 (pathState s i).regs.rsi 8 := by rw [ptr]; exact apartOut
      have ⟨keep, bytes⟩ := widthKeep _ bound base (pathState s i) live out
      exact ⟨keep.trans ptr, bytes.trans mapped⟩
  let p := Quic.Vlen.X86_64.program base
  let final := Quic.Vlen.X86_64.final base s
  have main (n i : Nat) (h : i+n = fuel s) :
      widthRun base n (pathState s i) = some (final, Quic.Vlen.X86_64.pcs p n (pathState s i)) := by
    induction n generalizing i with
    | zero =>
      change some (pathState s i,[]) = some (final,[])
      have same : i = fuel s := by omega
      rw [same]
      exact congrArg (fun u : Cpu => some (u,[]))
        (Quic.Vlen.X86_64.run_to_path base s e _ (Nat.le_refl _)).symm
    | succ n ih =>
      have lt : i < fuel s := by omega
      have ⟨pc, live⟩ := Quic.Vlen.X86_64.path_pc base s e i lt
      have ⟨_,bytes⟩ := inv i (by omega)
      let j := (path s)[i]!
      have small := Quic.Vlen.X86_64.path_index_bound s i lt
      have ⟨dec, bound⟩ := decodeIndex j small
      have atPC : (pathState s i).rip = base + BitVec.ofNat 64 offsets[j]! := pc
      have diff : (pathState s i).rip - base = BitVec.ofNat 64 offsets[j]! := by rw [atPC]; bv_omega
      have fetch : widthFetch base (pathState s i) = some instructions[j]! := by
        unfold widthFetch
        rw [bytes,diff,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
        exact dec
      have prog : p.at? (pathState s i).rip = some instructions[j]! := by
        rw [pc]
        exact Quic.Vlen.X86_64.program_fetch base j small
      have exactStep : stepP p (pathState s i) = pathState s (i+1) := by
        simp [stepP, Cpu.stopped, live, prog, pathState, j]
      have tail := ih (i+1) (by omega)
      change widthRun base (n+1) (pathState s i) = _
      simp only [widthRun,live,Option.isSome_none,Bool.false_eq_true,if_false,fetch, Option.bind_some,
        Quic.Vlen.X86_64.pcs,exactStep]
      change (do
        let (t, trace) ← widthRun base n (pathState s (i+1))
        pure (t, (pathState s i).rip :: trace)) = _
      rw [tail]
      rfl
  exact main (fuel s) 0 (Nat.zero_add _)

end Quic.TPInt.X86_64

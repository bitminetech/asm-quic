import Expected.QuicTPIntX86_64LeafFlags
import Proofs.QuicVlenX86_64

namespace Quic.TPInt.X86_64

open X86

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def DirectionPreserving (i : Instr) : Prop :=
  ∀ s, (step i s).flags.df = s.flags.df

private theorem moveDf (size : Size) (dst src : Operand) (n : Nat) :
    DirectionPreserving ⟨.mov size dst src,n⟩ := by
  intro s
  cases dst <;> simp [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setRipChecked,
    Cpu.writeOperand, Cpu.setReg, Cpu.writeMem] <;>
    repeat first | split | rfl

private theorem jumpDf (target : Val) (n : Nat) :
    DirectionPreserving ⟨.jmp (.rel target),n⟩ := by
  intro s
  simp [step, Cpu.halt, Cpu.setRip, Cpu.setRipChecked] <;> repeat first | split | rfl

private theorem conditionalDf (cc : Cc) (target : Val) (n : Nat) :
    DirectionPreserving ⟨.jcc cc target,n⟩ := by
  intro s
  simp [step, Cpu.halt, Cpu.setRip, Cpu.setRipChecked] <;> repeat first | split | rfl

private theorem retDf (n : Nat) :
    DirectionPreserving ⟨.ret,n⟩ := by
  intro s
  simp [step, Cpu.halt, Cpu.setRip, Cpu.setRipChecked, Cpu.setReg, Cpu.popValue] <;>
    repeat first | split | rfl

private theorem cmpDf (size : Size) (dst src : Operand) (n : Nat) :
    DirectionPreserving ⟨.bin .cmp size dst src,n⟩ := by
  intro s
  simp [step, Cpu.halt, Cpu.setRip, Cpu.setFlags, Flags.sub, Flags.fromResult] <;>
    repeat first | split | rfl

private theorem logicDf (op : BinKind) (allowed : op = .xor ∨ op = .or ∨ op = .test)
    (size : Size) (dst : GPR) (src : Operand) (n : Nat) :
    DirectionPreserving ⟨.bin op size (.reg dst) src,n⟩ := by
  intro s
  rcases allowed with rfl | rfl | rfl <;>
    simp [step, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg,
      Cpu.undefBit, Flags.logic, Flags.fromResult] <;> repeat first | split | rfl

private theorem subDf (size : Size) (dst : GPR) (src : Operand) (n : Nat) :
    DirectionPreserving ⟨.bin .sub size (.reg dst) src,n⟩ := by
  intro s
  simp [step, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg, Flags.sub, Flags.fromResult] <;>
    repeat first | split | rfl

private theorem shiftDf (size : Size) (dst : GPR) (amount : ShiftAmt) (n : Nat) :
    DirectionPreserving ⟨.shift .shr size (.reg dst) amount,n⟩ := by
  intro s
  simp [step, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.writeOperand, Cpu.setReg, Cpu.undefBit,
    Flags.logic, Flags.fromResult] <;> repeat first | split | rfl

private theorem widthInstrDf (i : Nat) (small : i < 14) :
    DirectionPreserving (Quic.Vlen.X86_64.instructions[i]!) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact moveDf .q (.reg .rdx) (.mem {base := some .rdi}) 3
  · exact moveDf .d (.reg .rax) (.imm 1) 5
  · exact cmpDf .q (.reg .rdx) (.imm 64) 4
  · exact conditionalDf .b 33 2
  · exact moveDf .d (.reg .rax) (.imm 2) 5
  · exact cmpDf .q (.reg .rdx) (.imm 16384) 7
  · exact conditionalDf .b 19 2
  · exact moveDf .d (.reg .rax) (.imm 4) 5
  · exact cmpDf .q (.reg .rdx) (.imm 1073741824) 7
  · exact conditionalDf .b 5 2
  · exact moveDf .d (.reg .rax) (.imm 8) 5
  · exact moveDf .q (.mem {base := some .rsi}) (.reg .rax) 3
  · exact logicDf .xor (Or.inl rfl) .d .rax (.reg .rax) 2
  · exact retDf 1

private theorem widthDirection (base : Val) (s : Cpu) (e : Quic.Vlen.X86_64.Entry base s) :
    (Quic.Vlen.X86_64.final base s).flags.df = s.flags.df := by
  unfold Quic.Vlen.X86_64.final
  rw [Quic.Vlen.X86_64.run_to_path base s e _ (Nat.le_refl _)]
  generalize hs : Quic.Vlen.X86_64.fuel s = n
  have steps (i : Nat) (bound : i ≤ n) : (Quic.Vlen.X86_64.pathState s i).flags.df = s.flags.df := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have inside : i < Quic.Vlen.X86_64.fuel s := by omega
      have stepDf := widthInstrDf _ (Quic.Vlen.X86_64.path_index_bound s i inside)
      exact (stepDf _).trans (ih (by omega))
  exact steps n (Nat.le_refl _)

private theorem writerDecodedDf (bs : List UInt8) (i : Instr)
    (h : Quic.Vput.X86_64.decode bs = some i) : DirectionPreserving i := by
  fun_cases Quic.Vput.X86_64.decode bs <;>
    simp_all only [Quic.Vput.X86_64.decode, Option.some.injEq, reduceCtorEq] <;>
    subst i
  · exact moveDf .q (.reg .rax) (.mem {base := some .rdi}) 3
  · exact moveDf .d (.reg .rcx) (.imm 1) 5
  · exact cmpDf .q (.reg .rax) (.imm 64) 4
  · exact conditionalDf .b 58 2
  · exact moveDf .d (.reg .rcx) (.imm 2) 5
  · exact cmpDf .q (.reg .rax) (.imm 16384) 6
  · exact conditionalDf .b 40 2
  · exact moveDf .d (.reg .rcx) (.imm 4) 5
  · exact cmpDf .q (.reg .rax) (.imm 1073741824) 6
  · exact conditionalDf .b 20 2
  · exact moveDf .d (.reg .rcx) (.imm 8) 5
  · exact moveDf .q (.reg .r8) (.imm (-4611686018427387904)) 10
  · exact logicDf .or (Or.inr (Or.inl rfl)) .q .rax (.reg .r8) 3
  · exact jumpDf 12 2
  · exact logicDf .or (Or.inr (Or.inl rfl)) .d .rax (.imm 2147483648) 5
  · exact jumpDf 5 2
  · exact logicDf .or (Or.inr (Or.inl rfl)) .d .rax (.imm 16384) 5
  · exact cmpDf .q (.reg .rcx) (.mem {base := some .rsi}) 3
  · exact conditionalDf .a 23 2
  · exact moveDf .q (.mem {base := some .rdx}) (.reg .rcx) 3
  · exact subDf .q .rcx (.imm 1) 4
  · exact moveDf .b (.mem {base := some .rdx, index := some .rcx, disp := 8}) (.reg .rax) 4
  · exact shiftDf .q .rax (.imm8 8) 4
  · exact logicDf .test (Or.inr (Or.inr rfl)) .q .rcx (.reg .rcx) 3
  · exact conditionalDf .ne (-17) 2
  · exact logicDf .xor (Or.inl rfl) .d .rax (.reg .rax) 2
  · exact retDf 1
  · exact moveDf .d (.reg .rax) (.imm 1) 5

private theorem writerDirection (base : Val) (n : Nat) (s t : Cpu)
    (events : List Quic.Vput.X86_64.Observation)
    (ran : Quic.Vput.X86_64.run base n s = some (t,events)) : t.flags.df = s.flags.df := by
  induction n generalizing s t events with
  | zero =>
    have st := congrArg Prod.fst (Option.some.inj ran)
    exact congrArg (fun u : Cpu => u.flags.df) st.symm
  | succ n ih =>
    simp only [Quic.Vput.X86_64.run] at ran
    split at ran
    · contradiction
    · cases f : Quic.Vput.X86_64.fetch base s with
      | none => simp [f] at ran
      | some i =>
        cases r : Quic.Vput.X86_64.run base n (step i s) with
        | none => simp [f,r] at ran
        | some out =>
          obtain ⟨u,rest⟩ := out
          have later := ih _ _ _ r
          simp [f,r] at ran
          exact (congrArg (fun x : Cpu => x.flags.df) ran.1.symm).trans
            (later.trans (writerDecodedDf _ _ f s))

theorem leaf_direction_equal : LeafDirectionExpected := ⟨widthDirection,writerDirection⟩

end Quic.TPInt.X86_64

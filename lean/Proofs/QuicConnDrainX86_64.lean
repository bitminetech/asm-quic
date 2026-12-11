import Expected.QuicConnDrainX86_64
import Proofs.QuicCloseTimerX86_64Prefix

namespace Quic.ConnDrain.X86_64

open X86
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.X86_64 (address ambient nonvolatile)
open Quic.CloseTimer.X86_64 (foldRead subApart separateOffset apartSymm stableWord)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private def maybeError (s : Cpu) : List (Word × Word) :=
  if lifecycle s = 3 then [] else [(s.regs.rdi + errorOffset, s.mem.readSize .q s.regs.rdx)]

def stores (s : Cpu) (i : Nat) : List (Word × Word) :=
  if i < 7 ∨ 13 ≤ i ∧ i ≠ 15 then []
  else if i = 7 then maybeError s
  else if i < 12 then maybeError s ++ [(s.regs.rdi + stateOffset, 4)]
  else prefixStores s

private def offset (short : Bool) (i : Nat) : Nat :=
  [0, 4, 8, 10, 14, 16, 19, 23, 31, 35, 39, 45, 49,
    (if short then 51 else 54), (if short then 53 else 56)][i]!

private def logic (s : Cpu) (sz : Size) (v : Word) : Cpu :=
  {s with flags := Flags.logic sz v s.oracle.draw.1 s.flags, oracle := s.oracle.draw.2}

private def stateAt (short : Bool) (base : Word) (s : Cpu) (i : Nat) : Cpu :=
  if i = 0 then s
  else
    let cmp := if i ≤ 1 then s else
      let first := Flags.sub .q (lifecycle s) 4 s.flags
      {s with flags := if i ≤ 3 ∨ 13 ≤ i ∧ i ≠ 15 then first
        else Flags.sub .q (lifecycle s) 3 first}
    let first := if i = 10 then logic cmp .q (flags s ||| 4) else cmp
    let last := if i = 11 ∨ i = 12 ∨ i = 15 then
      logic (logic cmp .q (flags s ||| 4)) .q ((flags s ||| 4) &&& ~~~512)
      else if i = 14 ∨ i = 16 then logic cmp .d 0 else first
    let value := if i ≤ 5 ∨ (i = 7 ∨ i = 8) ∧ lifecycle s = 3 ∨ i = 13 then lifecycle s
      else if i ≤ 8 then s.mem.readSize .q s.regs.rdx
      else if i = 9 then flags s
      else if i = 10 then flags s ||| 4
      else if i = 14 ∨ i = 16 then 0
      else (flags s ||| 4) &&& ~~~512
    let regs := {s.regs with rax := value, rsp := if i = 16 then s.regs.rsp + 8 else s.regs.rsp}
    let pc := if i = 15 then timerBase base else
      if i = 16 then s.mem.readSize .q s.regs.rsp else address base (offset short i)
    {last with regs := regs, rip := pc, mem := applyStores s.mem (stores s i)}

private def load (r : GPR) (d : BitVec 64) (n : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem {base := some r, disp := d}), n⟩

private def save (arg : Operand) (d : BitVec 64) (n : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rdi, disp := d}) arg, n⟩

private def instruction (short : Bool) : Nat → Instr
  | 0 => load .rdi 8 4
  | 1 => ⟨.bin .cmp .q (.reg .rax) (.imm 4), 4⟩
  | 2 => ⟨.jcc .ae (if short then 41 else 44), 2⟩
  | 3 => ⟨.bin .cmp .q (.reg .rax) (.imm 3), 4⟩
  | 4 => ⟨.jcc .e 7, 2⟩
  | 5 => load .rdx 0 3
  | 6 => save (.reg .rax) 80 4
  | 7 => save (.imm 4) 8 8
  | 8 => load .rdi 72 4
  | 9 => ⟨.bin .or .q (.reg .rax) (.imm 4), 4⟩
  | 10 => ⟨.bin .and .q (.reg .rax) (.imm (-513)), 6⟩
  | 11 => save (.reg .rax) 72 4
  | 12 => if short then ⟨.jmp (.rel 45), 2⟩ else ⟨.jmp (.rel 42), 5⟩
  | 13 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | _ => ⟨.ret, 1⟩

private def following (s : Cpu) : Nat → Nat
  | 2 => if 4 ≤ (lifecycle s).toNat then 13 else 3
  | 4 => if lifecycle s = 3 then 7 else 5
  | 12 => 15
  | 14 => 16
  | i => i + 1

private theorem choices {i : Nat} (hi : i < 15) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega

private theorem cmpCarry (x : Word) (f : Flags) :
    (Flags.sub .q x 4#64 f).cf = decide (x.toNat < 4) := by
  simp [Flags.sub, Flags.subCF, Value.uval, Size.bits]

private theorem allOnes (v : Word) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem cmpZero (x : Word) (f : Flags) :
    (Flags.sub .q x 3#64 f).zf = decide (x = 3) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    allOnes]
  have zero : x - 3#64 = 0#64 ↔ x = 3#64 := by constructor <;> intro h <;> bv_omega
  exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (zero.trans (Iff.of_eq decide_eq_true_eq.symm)))

private theorem flagsStable (s : Cpu) :
    (applyStores s.mem (stores s 8)).readSize .q (s.regs.rdi + flagsOffset) = flags s := by
  have stateSep : apart (s.regs.rdi + flagsOffset) 8 (s.regs.rdi + stateOffset) 8 :=
    apartSymm (separateOffset (i := 8) (j := 72) _ (by decide) (by decide))
  have errorSep : apart (s.regs.rdi + flagsOffset) 8 (s.regs.rdi + errorOffset) 8 :=
    separateOffset (i := 72) (j := 80) _ (by decide) (by decide)
  by_cases c : lifecycle s = 3#64
  · simpa [applyStores, stores, maybeError, c, flags] using stableWord s.mem _ _ 4 stateSep
  · have final := stableWord (s.mem.writeSize .q (s.regs.rdi + errorOffset) (s.mem.readSize .q s.regs.rdx))
        (s.regs.rdi + flagsOffset) (s.regs.rdi + stateOffset) 4 stateSep
    simpa [applyStores, stores, maybeError, c, flags] using final.trans (stableWord s.mem _ _ _ errorSep)

private theorem evalStep (short : Bool) (base : Word) (s : Cpu) (e : Entry short base s r w x)
    (i : Nat) (hi : i < 15) (route : i = 6 → lifecycle s ≠ 3) :
    step (instruction short i) (stateAt short base s i) = stateAt short base s (following s i) := by
  have alive : s.ms = none := e.timer.live
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := e.timer.returnCanonical
  have target : canonical (base + 96#64) = true := by simpa [address] using e.timer.codeCanonical 0 (by decide)
  have done : canonical (address base (offset short 13)) = true :=
    e.codeCanonical _ (by cases short <;> decide +kernel)
  have keep : canonical (base + 23#64) = true := e.codeCanonical _ (by cases short <;> decide +kernel)
  have oldTarget : canonical (base + (if short then 51#64 else 54#64)) = true := by cases short <;> exact done
  have stable := flagsStable s
  simp only [applyStores, stores, List.foldl_append, List.foldl_cons, List.foldl_nil] at stable
  rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case' inr.inr.inl =>
    by_cases q4 : 4 ≤ (lifecycle s).toNat
  case' inr.inr.inr.inr.inl =>
    by_cases q3 : lifecycle s = 3#64
  case' inr.inr.inr.inr.inr.inr.inl =>
    have noLocal : lifecycle s ≠ 3#64 := route rfl
  all_goals cases short
  all_goals simp [flagsOffset, stateOffset, maybeError, errorOffset, lifecycle] at stable
  all_goals simp [offset, address] at done oldTarget
  all_goals
    simp (config := {dsimp := false, maxSteps := 15000}) [instruction, load, save, stateAt, offset,
      step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setRipChecked,
      Cpu.setFlags, Cpu.writeMem, Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Size.mask, BitVec.and_allOnes, Cpu.halt, Cc.eval,
      allOnes, cmpCarry, cmpZero, e.ip, address, BitVec.add_assoc, timerBase, following,
      applyStores, stores, maybeError, prefixStores, logic, route, Nat.not_lt,
      stateOffset, errorOffset, flagsOffset, *] at ⊢
  all_goals
    try simp [stateOffset, errorOffset, flagsOffset, lifecycle, *]
  all_goals
    try simp [allOnes, cmpCarry, cmpZero, Nat.not_lt, *, stateOffset, errorOffset, flagsOffset]

  all_goals exact stable

theorem storeSep {b n} (s : Cpu) (h : apart b n s.regs.rdi connectionSize) (i : Nat) :
    ∀ st ∈ stores s i, apart b n st.1 8 := by
  have sub (k : Nat) (hk : k + 8 ≤ connectionSize) :
      apart b n (s.regs.rdi + BitVec.ofNat 64 k) 8 := by
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := k) (m := n) (n := 8) (by omega) hk
  intro u hu
  unfold stores at hu
  split at hu
  · simp at hu
  · split at hu
    · unfold maybeError at hu
      split at hu <;> simp at hu
      subst u
      exact sub 80 (by decide)
    · split at hu
      · unfold maybeError at hu
        split at hu <;> simp at hu
        · subst u; exact sub 8 (by decide)
        · rcases hu with rfl | rfl
          · exact sub 80 (by decide)
          · exact sub 8 (by decide)
      · unfold prefixStores at hu
        split at hu <;> simp at hu
        · rcases hu with rfl | rfl
          · exact sub 8 (by decide)
          · exact sub 72 (by decide)
        · rcases hu with rfl | rfl | rfl
          · exact sub 80 (by decide)
          · exact sub 8 (by decide)
          · exact sub 72 (by decide)

private def event (short : Bool) (base : Word) (s : Cpu) (i : Nat) : Event :=
  let pc := address base (offset short i)
  match i with
  | 0 => (pc, [(s.regs.rdi + stateOffset, 8)], [])
  | 5 => (pc, [(s.regs.rdx, 8)], [])
  | 6 => (pc, [], [(s.regs.rdi + errorOffset, 8)])
  | 7 => (pc, [], [(s.regs.rdi + stateOffset, 8)])
  | 8 => (pc, [(s.regs.rdi + flagsOffset, 8)], [])
  | 11 => (pc, [], [(s.regs.rdi + flagsOffset, 8)])
  | 14 => (pc, [(s.regs.rsp, 8)], [])
  | _ => (pc, [], [])

private theorem fetchStep (short : Bool) (base : Word) (s : Cpu)
    (e : Entry short base s r w x) (i : Nat) (hi : i < 15) (j : Nat)
    (follows : following s i = j) (route : i = 6 → lifecycle s ≠ 3)
    {trace : List Event} {t : Cpu} (rest : Fetched short base (stateAt short base s j) trace t) :
    Fetched short base (stateAt short base s i) (event short base s i :: trace) t := by
  have pc : (stateAt short base s i).rip = address base (offset short i) := by
    by_cases z : i = 0
    · subst i; simp [stateAt, e.ip, offset, address]
    · simp [stateAt, z, show i ≠ 15 by omega, show i ≠ 16 by omega]
  have mem : (stateAt short base s i).mem = applyStores s.mem (stores s i) := by
    by_cases z : i = 0 <;> simp [stateAt, z, stores, applyStores]
  have alive : (stateAt short base s i).ms = none := by
    have live : s.ms = none := e.timer.live
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stateAt, logic, live]
  have loaded : memoryImage short base (stateAt short base s i).mem = image short := by
    rw [mem, ← e.loadedImage]
    unfold memoryImage
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec
      (foldRead (stores s i) base (image short).length s.mem (storeSep s e.codeConn i) j
        (List.mem_range.mp hj))
  have diff : address base (offset short i) - base = BitVec.ofNat 64 (offset short i) := by
    unfold address
    bv_omega
  have bound : offset short i < 2^64 := by
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases short <;> decide +kernel
  have fetched : fetch short base (stateAt short base s i) = some (instruction short i) := by
    unfold fetch
    rw [loaded, pc, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases short <;> decide +kernel
  have seen : observe (stateAt short base s i) (instruction short i) = event short base s i := by
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases short <;>
      simp [observe, instruction, load, save, event, Quic.CloseTimer.Registered.embed,
        Quic.CloseTimer.X86_64.observe, Quic.PTOPeriodUncapped.X86_64.observe, pc,
        stateAt, e.ip, address, offset, logic, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        stateOffset, errorOffset, flagsOffset]
  have step := evalStep short base s e i hi route
  rw [follows] at step
  rw [← seen]
  rw [← step] at rest
  exact .next alive fetched rest

private theorem savedAt (short : Bool) (base : Word) (s : Cpu) (e : Entry short base s r w x) (i : Nat)
    (hi : i = 15 ∨ i = 16) : Saved s (stateAt short base s i) := by
  have live : s.ms = none := e.timer.live
  rcases hi with rfl | rfl <;>
    simp [Saved, stateAt, logic, live, nonvolatile, ambient, Flags.logic, Flags.sub, Flags.fromResult]

theorem prefix_equal : PrefixExpected := by
  intro short base s r w x e
  by_cases old : 4 ≤ (lifecycle s).toNat
  · let t := stateAt short base s 16
    have done : Fetched short base t [] t := .done _
    have q14 := fetchStep short base s e 14 (by decide) 16 rfl (by omega) done
    have q13 := fetchStep short base s e 13 (by decide) 14 rfl (by omega) q14
    have q2 := fetchStep short base s e 2 (by decide) 13 (by simp [following, old]) (by omega) q13
    have q1 := fetchStep short base s e 1 (by decide) 2 rfl (by omega) q2
    have q0 := fetchStep short base s e 0 (by decide) 1 rfl (by omega) q1
    refine ⟨t, ?_, savedAt short base s e 16 (Or.inr rfl), ?_⟩
    · cases short <;> simpa [stateAt, frontTrace, event, old, offset, plain] using q0
    · simp [old, t, stateAt, logic, stores, applyStores]
  · let t := stateAt short base s 15
    have done : Fetched short base t [] t := .done _
    have q12 := fetchStep short base s e 12 (by decide) 15 rfl (by omega) done
    have q11 := fetchStep short base s e 11 (by decide) 12 rfl (by omega) q12
    have q10 := fetchStep short base s e 10 (by decide) 11 rfl (by omega) q11
    have q9 := fetchStep short base s e 9 (by decide) 10 rfl (by omega) q10
    have q8 := fetchStep short base s e 8 (by decide) 9 rfl (by omega) q9
    have q7 := fetchStep short base s e 7 (by decide) 8 rfl (by omega) q8
    refine ⟨t, ?_, savedAt short base s e 15 (Or.inl rfl), ?_⟩
    · by_cases close : lifecycle s = 3#64
      · have q4 := fetchStep short base s e 4 (by decide) 7 (by simp [following, close]) (by omega) q7
        have q3 := fetchStep short base s e 3 (by decide) 4 rfl (by omega) q4
        have q2 := fetchStep short base s e 2 (by decide) 3 (by simp [following, old]) (by omega) q3
        have q1 := fetchStep short base s e 1 (by decide) 2 rfl (by omega) q2
        have q0 := fetchStep short base s e 0 (by decide) 1 rfl (by omega) q1
        simpa [stateAt, frontTrace, event, offset, old, close, plain] using q0
      · have q6 := fetchStep short base s e 6 (by decide) 7 rfl (fun _ => close) q7
        have q5 := fetchStep short base s e 5 (by decide) 6 rfl (by omega) q6
        have q4 := fetchStep short base s e 4 (by decide) 5 (by simp [following, close]) (by omega) q5
        have q3 := fetchStep short base s e 3 (by decide) 4 rfl (by omega) q4
        have q2 := fetchStep short base s e 2 (by decide) 3 (by simp [following, old]) (by omega) q3
        have q1 := fetchStep short base s e 1 (by decide) 2 rfl (by omega) q2
        have q0 := fetchStep short base s e 0 (by decide) 1 rfl (by omega) q1
        simpa [stateAt, frontTrace, event, offset, old, close, plain] using q0
    · simp [old, t, stateAt, logic, stores, Flags.logic, Flags.sub, Flags.fromResult]

end Quic.ConnDrain.X86_64

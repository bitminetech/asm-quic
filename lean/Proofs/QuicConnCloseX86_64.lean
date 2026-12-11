import Expected.QuicConnCloseX86_64
import Proofs.QuicCloseTimerX86_64Prefix

namespace Quic.ConnClose.X86_64

open X86
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.X86_64 (address ambient nonvolatile)
open Quic.CloseTimer.X86_64 (foldRead subApart separateOffset apartSymm stableWord)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def stores (s : Cpu) (i : Nat) : List (Word × Word) :=
  if i < 4 ∨ i = 13 ∨ i = 14 ∨ i = 16 then []
  else if i < 8 then errorStores s
  else if i < 9 then errorStores s ++ reasonStores s
  else if i < 12 then errorStores s ++ reasonStores s ++ [(s.regs.rdi + stateOffset, 3)]
  else prefixStores s

private def offset (i : Nat) : Nat :=
  [0, 5, 7, 10, 14, 19, 21, 24, 28, 36, 40, 46, 50, 55, 57][i]!

private def logic (s : Cpu) (sz : Size) (v : Word) : Cpu :=
  {s with flags := Flags.logic sz v s.oracle.draw.1 s.flags, oracle := s.oracle.draw.2}

private def stateAt (base : Word) (s : Cpu) (i : Nat) : Cpu :=
  if i = 0 then s
  else
    let first := Flags.sub .q (lifecycle s) 3 s.flags
    let cmpFlags := if i ≤ 4 ∨ i = 13 ∨ i = 14 ∨ i = 16 then first
      else Flags.sub .q (priorReason s) 0 first
    let cmp := {s with flags := cmpFlags}
    let last := if i = 11 ∨ i = 12 ∨ i = 15 then logic cmp .q (flags s ||| 516)
      else if i = 14 ∨ i = 16 then logic cmp .d 0 else cmp
    let value := if i ≤ 2 ∨ i = 13 then s.regs.rax
      else if i ≤ 6 then s.mem.readSize .q s.regs.rdx
      else if i = 7 then s.mem.readSize .q s.regs.rcx
      else if i ≤ 9 then if priorReason s = 0#64 then s.mem.readSize .q s.regs.rcx else s.mem.readSize .q s.regs.rdx
      else if i = 10 then flags s
      else if i = 14 ∨ i = 16 then 0
      else flags s ||| 516
    let regs := {s.regs with rax := value, rsp := if i = 16 then s.regs.rsp + 8 else s.regs.rsp}
    let pc := if i = 15 then timerBase base else
      if i = 16 then s.mem.readSize .q s.regs.rsp else address base (offset i)
    {last with regs := regs, rip := pc, mem := applyStores s.mem (stores s i)}

private def instruction : Nat → Instr
  | 0 => ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 8}) (.imm 3), 5⟩
  | 1 => ⟨.jcc .ae 48, 2⟩
  | 2 => ⟨.mov .q (.reg .rax) (.mem {base := some .rdx}), 3⟩
  | 3 => ⟨.mov .q (.mem {base := some .rdi, disp := 80}) (.reg .rax), 4⟩
  | 4 => ⟨.bin .cmp .q (.mem {base := some .rdi, disp := 88}) (.imm 0), 5⟩
  | 5 => ⟨.jcc .ne 7, 2⟩
  | 6 => ⟨.mov .q (.reg .rax) (.mem {base := some .rcx}), 3⟩
  | 7 => ⟨.mov .q (.mem {base := some .rdi, disp := 88}) (.reg .rax), 4⟩
  | 8 => ⟨.mov .q (.mem {base := some .rdi, disp := 8}) (.imm 3), 8⟩
  | 9 => ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 72}), 4⟩
  | 10 => ⟨.bin .or .q (.reg .rax) (.imm 516), 6⟩
  | 11 => ⟨.mov .q (.mem {base := some .rdi, disp := 72}) (.reg .rax), 4⟩
  | 12 => ⟨.jmp (.rel 137), 5⟩
  | 13 => ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | _ => ⟨.ret, 1⟩

private def following (s : Cpu) : Nat → Nat
  | 1 => if 3 ≤ (lifecycle s).toNat then 13 else 2
  | 5 => if priorReason s = 0#64 then 6 else 8
  | 12 => 15
  | 14 => 16
  | i => i + 1

private theorem choices {i : Nat} (hi : i < 15) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega

private theorem cmpCarry (x : Word) (f : Flags) :
    (Flags.sub .q x 3#64 f).cf = decide (x.toNat < 3) := by
  simp [Flags.sub, Flags.subCF, Value.uval, Size.bits]

private theorem allOnes (v : Word) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

private theorem cmpZero (x : Word) (f : Flags) :
    (Flags.sub .q x 0#64 f).zf = decide (x = 0#64) := by
  simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask,
    allOnes]
  exact Bool.eq_iff_iff.mpr (beq_iff_eq.trans (Iff.of_eq decide_eq_true_eq.symm))

private theorem readsStable (m : Mem) (xs : List (Word × Word)) (a : Word)
    (sep : ∀ st ∈ xs, apart a 8 st.1 8) :
    (applyStores m xs).readSize .q a = m.readSize .q a := by
  induction xs generalizing m with
  | nil => rfl
  | cons head xs ih =>
    change (applyStores (m.writeSize .q head.1 head.2) xs).readSize .q a = _
    rw [ih _ (fun st mem => sep st (List.mem_cons_of_mem _ mem)), stableWord]
    exact sep head List.mem_cons_self

theorem storeSep {b n} (s : Cpu) (h : apart b n s.regs.rdi connectionSize) (i : Nat) :
    ∀ st ∈ stores s i, apart b n st.1 8 := by
  have sub (k : Nat) (hk : k + 8 ≤ connectionSize) :
      apart b n (s.regs.rdi + BitVec.ofNat 64 k) 8 := by
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := k) (m := n) (n := 8) (by omega) hk
  intro st mem
  by_cases zero : priorReason s = 0#64
  all_goals
    unfold stores at mem
    repeat' first | split at mem | (simp [prefixStores, errorStores, reasonStores, zero] at mem; done)
    all_goals
      simp [prefixStores, errorStores, reasonStores, zero] at mem
      (repeat' rcases mem with rfl | mem) <;>
        first | exact sub 80 (by decide) | exact sub 88 (by decide) |
              exact sub 8 (by decide) | exact sub 72 (by decide)

private theorem flagsStable (s : Cpu) :
    (applyStores s.mem (stores s 9)).readSize .q (s.regs.rdi + flagsOffset) = flags s := by
  apply readsStable
  intro st mem
  by_cases zero : priorReason s = 0#64
  all_goals
    simp [stores, errorStores, reasonStores, zero] at mem
    (repeat' rcases mem with rfl | mem) <;>
      first
      | exact separateOffset (i := 72) (j := 80) (m := 8) (n := 8) s.regs.rdi (by decide) (by decide)
      | exact separateOffset (i := 72) (j := 88) (m := 8) (n := 8) s.regs.rdi (by decide) (by decide)
      | exact apartSymm (separateOffset (i := 8) (j := 72) (m := 8) (n := 8) s.regs.rdi (by decide) (by decide))

private theorem evalStep (base : Word) (s : Cpu) (e : Entry base s r w x)
    (i : Nat) (hi : i < 15) (route : i = 7 → priorReason s = 0#64) :
    step (instruction i) (stateAt base s i) = stateAt base s (following s i) := by
  have alive : s.ms = none := e.timer.live
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := e.timer.returnCanonical
  have target : canonical (base + 192#64) = true := by simpa [address] using e.timer.codeCanonical 0 (by decide)
  have oldTarget : canonical (base + 55#64) = true := e.codeCanonical 55 (by decide)
  have keep : canonical (base + 28#64) = true := e.codeCanonical 28 (by decide)
  have stable := flagsStable s
  have reasonStable := readsStable s.mem (stores s 6) s.regs.rcx (storeSep s e.reasonConn 6)
  have priorStable := stableWord s.mem (s.regs.rdi + reasonOffset) (s.regs.rdi + errorOffset)
    (s.mem.readSize .q s.regs.rdx)
    (apartSymm (separateOffset (i := 80) (j := 88) (m := 8) (n := 8) s.regs.rdi (by decide) (by decide)))
  simp [applyStores, stores, errorStores, reasonStores, stateOffset, errorOffset, flagsOffset, reasonOffset,
    priorReason, flags] at stable reasonStable priorStable
  rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case' inr.inl =>
    by_cases old : 3 ≤ (lifecycle s).toNat
  case' inr.inr.inr.inr.inr.inl =>
    by_cases zero : priorReason s = 0#64
  case' inr.inr.inr.inr.inr.inr.inr.inl =>
    have zero := route rfl
  all_goals try simp [lifecycle, stateOffset] at old
  all_goals try simp [priorReason, reasonOffset] at zero
  all_goals
    simp (config := {dsimp := false, maxSteps := 15000}) [instruction, stateAt, offset,
      step, Cpu.stopped, alive, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setRipChecked,
      Cpu.setFlags, Cpu.writeMem, Cpu.undefBit, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Size.mask, BitVec.and_allOnes, Cpu.halt, Cc.eval,
      allOnes, cmpCarry, cmpZero, e.ip, address, BitVec.add_assoc, timerBase, following,
      applyStores, stores, errorStores, reasonStores, prefixStores, logic, Nat.not_lt, Nat.not_le.mpr,
      lifecycle, priorReason, flags, stateOffset, errorOffset, flagsOffset, reasonOffset, *]
  all_goals try simp [stateOffset, errorOffset, flagsOffset, reasonOffset, lifecycle, priorReason, *]
  all_goals try simp [cmpCarry, cmpZero, Nat.not_lt, Nat.not_le.mpr, *]

private def event (base : Word) (s : Cpu) (i : Nat) : Event :=
  let pc := address base (offset i)
  match i with
  | 0 => (pc, [(s.regs.rdi + stateOffset, 8)], [])
  | 2 => (pc, [(s.regs.rdx, 8)], [])
  | 3 => (pc, [], [(s.regs.rdi + errorOffset, 8)])
  | 4 => (pc, [(s.regs.rdi + reasonOffset, 8)], [])
  | 6 => (pc, [(s.regs.rcx, 8)], [])
  | 7 => (pc, [], [(s.regs.rdi + reasonOffset, 8)])
  | 8 => (pc, [], [(s.regs.rdi + stateOffset, 8)])
  | 9 => (pc, [(s.regs.rdi + flagsOffset, 8)], [])
  | 11 => (pc, [], [(s.regs.rdi + flagsOffset, 8)])
  | 14 => (pc, [(s.regs.rsp, 8)], [])
  | _ => (pc, [], [])

private theorem fetchStep (base : Word) (s : Cpu)
    (e : Entry base s r w x) (i : Nat) (hi : i < 15) (j : Nat)
    (follows : following s i = j) (route : i = 7 → priorReason s = 0#64)
    {trace : List Event} {t : Cpu} (rest : Fetched base (stateAt base s j) trace t) :
    Fetched base (stateAt base s i) (event base s i :: trace) t := by
  have pc : (stateAt base s i).rip = address base (offset i) := by
    by_cases z : i = 0
    · subst i; simp [stateAt, e.ip, offset, address]
    · simp [stateAt, z, show i ≠ 15 by omega, show i ≠ 16 by omega]
  have mem : (stateAt base s i).mem = applyStores s.mem (stores s i) := by
    by_cases z : i = 0 <;> simp [stateAt, z, stores, applyStores]
  have alive : (stateAt base s i).ms = none := by
    have live : s.ms = none := e.timer.live
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [stateAt, logic, live]
  have loaded : memoryImage base (stateAt base s i).mem = image := by
    rw [mem, ← e.loadedImage]
    unfold memoryImage
    apply List.map_congr_left
    intro j hj
    exact congrArg UInt8.ofBitVec
      (foldRead (stores s i) base image.length s.mem (storeSep s e.codeConn i) j
        (List.mem_range.mp hj))
  have diff : address base (offset i) - base = BitVec.ofNat 64 (offset i) := by
    unfold address
    bv_omega
  have bound : offset i < 2^64 := by
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have fetched : fetch base (stateAt base s i) = some (instruction i) := by
    unfold fetch
    rw [loaded, pc, diff, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have seen : observe (stateAt base s i) (instruction i) = event base s i := by
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [observe, instruction, event, Quic.CloseTimer.Registered.embed,
        Quic.CloseTimer.X86_64.observe, Quic.PTOPeriodUncapped.X86_64.observe, pc,
        stateAt, e.ip, address, offset, logic, Ea.addr, Ea.offset, Regs.get, Size.bytes,
        stateOffset, errorOffset, flagsOffset, reasonOffset]
  have step := evalStep base s e i hi route
  rw [follows] at step
  rw [← seen]
  rw [← step] at rest
  exact .next alive fetched rest

private theorem savedAt (base : Word) (s : Cpu) (e : Entry base s r w x) (i : Nat)
    (hi : i = 15 ∨ i = 16) : Saved s (stateAt base s i) := by
  have live : s.ms = none := e.timer.live
  rcases hi with rfl | rfl <;>
    simp [Saved, stateAt, logic, live, nonvolatile, ambient, Flags.logic, Flags.sub, Flags.fromResult]

theorem prefix_equal : PrefixExpected := by
  intro base s r w x e
  by_cases old : 3 ≤ (lifecycle s).toNat
  · let t := stateAt base s 16
    have done : Fetched base t [] t := .done _
    have q14 := fetchStep base s e 14 (by decide) 16 rfl (by omega) done
    have q13 := fetchStep base s e 13 (by decide) 14 rfl (by omega) q14
    have q1 := fetchStep base s e 1 (by decide) 13 (by simp [following, old]) (by omega) q13
    have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
    refine ⟨t, ?_, savedAt base s e 16 (Or.inr rfl), ?_⟩
    · simpa [stateAt, frontTrace, event, old, offset, plain] using q0
    · simp [old, t, stateAt, logic, stores, applyStores]
  · let t := stateAt base s 15
    have done : Fetched base t [] t := .done _
    have q12 := fetchStep base s e 12 (by decide) 15 rfl (by omega) done
    have q11 := fetchStep base s e 11 (by decide) 12 rfl (by omega) q12
    have q10 := fetchStep base s e 10 (by decide) 11 rfl (by omega) q11
    have q9 := fetchStep base s e 9 (by decide) 10 rfl (by omega) q10
    have q8 := fetchStep base s e 8 (by decide) 9 rfl (by omega) q9
    refine ⟨t, ?_, savedAt base s e 15 (Or.inl rfl), ?_⟩
    · by_cases zero : priorReason s = 0#64
      · have q7 := fetchStep base s e 7 (by decide) 8 rfl (fun _ => zero) q8
        have q6 := fetchStep base s e 6 (by decide) 7 rfl (by omega) q7
        have q5 := fetchStep base s e 5 (by decide) 6 (by simp [following, zero]) (by omega) q6
        have q4 := fetchStep base s e 4 (by decide) 5 rfl (by omega) q5
        have q3 := fetchStep base s e 3 (by decide) 4 rfl (by omega) q4
        have q2 := fetchStep base s e 2 (by decide) 3 rfl (by omega) q3
        have q1 := fetchStep base s e 1 (by decide) 2 (by simp [following, old]) (by omega) q2
        have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
        simpa [stateAt, frontTrace, event, offset, old, zero, plain] using q0
      · have q5 := fetchStep base s e 5 (by decide) 8 (by simp [following, zero]) (by omega) q8
        have q4 := fetchStep base s e 4 (by decide) 5 rfl (by omega) q5
        have q3 := fetchStep base s e 3 (by decide) 4 rfl (by omega) q4
        have q2 := fetchStep base s e 2 (by decide) 3 rfl (by omega) q3
        have q1 := fetchStep base s e 1 (by decide) 2 (by simp [following, old]) (by omega) q2
        have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
        simpa [stateAt, frontTrace, event, offset, old, zero, plain] using q0
    · simp [old, t, stateAt, logic, stores, Flags.logic, Flags.sub, Flags.fromResult]

end Quic.ConnClose.X86_64

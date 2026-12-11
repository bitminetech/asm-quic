import Expected.QuicConnDrainARM64
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.ConnDrain.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart connectionSize)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr ambient)
open Quic.CloseTimer.ARM64 (Event Fetched observe frameImage subApart separateOffset apartSymm
  write64_readOutside frameRead statePerm)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private def compare (s : State) (x y : Word) : State :=
  s.setPState (AddWithCarry64 x (~~~y) true).2

private def errorStore (s : State) : List (Word × Word) :=
  if lifecycle s = 3 then [] else [(ptr s 0 + errorOffset, s.mem.read64 (ptr s 2))]

private def stores (s : State) (i : Nat) : List (Word × Word) :=
  if i < 7 ∨ 14 ≤ i ∧ i ≠ 16 then []
  else if i < 9 then errorStore s
  else if i < 13 then errorStore s ++ [(ptr s 0 + stateOffset, 4)]
  else prefixStores s

private def stateAt (base : Word) (s : State) (i : Nat) : State :=
  if i = 0 then s
  else
    let t := if i ≤ 1 then s else
      compare s (lifecycle s) (if i ≤ 3 ∨ 14 ≤ i ∧ i ≠ 16 then 4 else 3)
    let v := if i ≤ 5 ∨ i = 7 ∧ lifecycle s = 3 ∨ 14 ≤ i ∧ i ≠ 16 then lifecycle s
      else if i ≤ 7 then s.mem.read64 (ptr s 2)
      else if i ≤ 9 then 4
      else if i = 10 then flags s
      else if i = 11 then flags s ||| 4
      else (flags s ||| 4) &&& ~~~512
    let t := (t.writeReg64 (.gpr 9) v).setMem (applyStores s.mem (stores s i))
    let t := if i = 15 ∨ i = 17 then t.writeReg64 .x0 0 else t
    t.setPC (if i = 16 then timerBase base else if i = 17 then ptr s 30 else addr base i)

private def load9 (r : BitVec 5) (d : Word) : Instr :=
  .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr r) d)

private def save9 (d : Word) : Instr :=
  .str .X64 (.gpr 9) (.Offset (.gpr 0) d)

private def cmp9 (v : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr (.gpr 9) v false

private def instruction : Nat → Instr
  | 0 => load9 0 8
  | 1 => cmp9 4
  | 2 => .bCond .CS 48
  | 3 => cmp9 3
  | 4 => .bCond .EQ 12
  | 5 => load9 2 0
  | 6 => save9 80
  | 7 => .moveWide .W64 .MOVZ (.gpr 9) 4 0
  | 8 => save9 8
  | 9 => load9 0 72
  | 10 => .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 4
  | 11 => .logicalImm .W64 .AND (.gpr 9) (.gpr 9) (~~~512)
  | 12 => save9 72
  | 13 => .b 76
  | 14 => .moveWide .W64 .MOVZ (.gpr 0) 0 0
  | _ => .ret (.gpr 30)

private theorem choices {i : Nat} (h : i < 16) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
    i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨
    i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega

private theorem storeSep {b n} (s : State) (h : apart b n (ptr s 0) connectionSize)
    (i : Nat) : ∀ st ∈ stores s i, apart b n st.1 8 := by
  have separated (k : Nat) (hk : k + 8 ≤ connectionSize) :
      apart b n (ptr s 0 + BitVec.ofNat 64 k) 8 := by
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := k) (m := n) (n := 8) (by omega) hk
  have st := separated 8 (by decide)
  have fl := separated 72 (by decide)
  have er := separated 80 (by decide)
  intro w hw
  have onlyStores : ∀ u ∈ stores s i, u.1 = ptr s 0 + stateOffset ∨
      u.1 = ptr s 0 + flagsOffset ∨ u.1 = ptr s 0 + errorOffset := by
    intro u hu
    unfold stores at hu
    split at hu
    · simp at hu
    · split at hu
      · unfold errorStore at hu
        split at hu <;> simp at hu
        subst u
        simp
      · split at hu
        · unfold errorStore at hu
          split at hu <;> simp at hu
          · subst u; simp
          · rcases hu with rfl | rfl <;> simp
        · unfold prefixStores at hu
          split at hu <;> simp at hu
          · rcases hu with rfl | rfl <;> simp
          · rcases hu with rfl | rfl | rfl <;> simp
  rcases onlyStores w hw with q | q | q <;> rw [q]
  · exact st
  · exact fl
  · exact er

private theorem  compareCarry (x : Word) :
    (AddWithCarry64 x (~~~4) true).2.c = decide (4 ≤ x.toNat) := by
  change (1#65 + ((~~~(4#64)).setWidth 65 + x.setWidth 65)).msb = _
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  have bound := x.isLt
  change decide (2^64 ≤ (1 + ((2^64 - 5 + x.toNat % 2^65) % 2^65)) % 2^65) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem compareZero (x : Word) :
    (AddWithCarry64 x (~~~3) true).2.z = decide (x = 3) := by
  change (((1#65 + ((~~~(3#64)).setWidth 65 + x.setWidth 65)).setWidth 64) == 0) = _
  have h : (1#65 + ((~~~(3#64)).setWidth 65 + x.setWidth 65)).setWidth 64 = x - 3 := by
    simp [BitVec.setWidth_add]
    bv_omega
  rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor <;> intro h <;> bv_omega

private theorem readFlagsStable (s : State) :
    (applyStores s.mem (stores s 9)).read64 (ptr s 0 + flagsOffset) = flags s := by
  have stateSep : apart (ptr s 0 + flagsOffset) 8 (ptr s 0 + stateOffset) 8 :=
    apartSymm (separateOffset (i := 8) (j := 72) _ (by decide) (by decide))
  have errorSep : apart (ptr s 0 + flagsOffset) 8 (ptr s 0 + errorOffset) 8 :=
    separateOffset (i := 72) (j := 80) _ (by decide) (by decide)
  by_cases c : lifecycle s = 3#64
  · simpa [applyStores, stores, errorStore, c, flags] using
      write64_readOutside s.mem (ptr s 0 + stateOffset) (ptr s 0 + flagsOffset) 4 stateSep
  · have final := write64_readOutside
        (s.mem.write64 (ptr s 0 + errorOffset) (s.mem.read64 (ptr s 2)))
        (ptr s 0 + stateOffset) (ptr s 0 + flagsOffset) 4 stateSep
    exact (by
      simpa [applyStores, stores, errorStore, c] using final.trans
        (write64_readOutside s.mem _ _ _ errorSep))


private theorem evalStep (base : Word) (s : State) (e : Entry base s)
    (i : Nat) (hi : i < 16) :
    let j := match i with
      | 2 => if 4 ≤ (lifecycle s).toNat then 14 else 3
      | 4 => if lifecycle s = 3 then 7 else 5
      | 13 => 16
      | 15 => 17
      | _ => i + 1
    (i = 6 → lifecycle s ≠ 3) →
    (program base).evalInst (instruction i) (stateAt base s i) = stateAt base s j := by
  dsimp only
  intro hc
  have rstate := e.readState
  have rerror := e.readError
  have rflags := frameRead s.mem (stores s 9) _ 8 e.readFlags
  have wstate := (statePerm (stores s 8) s.mem _ 8).trans e.writeState
  have werror := (statePerm (stores s 6) s.mem _ 8).trans e.writeError
  have fstable := readFlagsStable s
  have wflags := (statePerm (stores s 12) s.mem _ 8).trans e.writeFlags
  rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [stores, errorStore, prefixStores, applyStores, lifecycle, flags, ptr, State.readReg64,
      RegFile.read, stateOffset, flagsOffset, errorOffset] at rstate rerror rflags wstate werror wflags fstable hc
  case' inr.inr.inl =>
    by_cases branch4 : 4 ≤ (s.mem.read64 (s.regs.regs 0#5 + 8#64)).toNat
  case' inr.inr.inr.inr.inl =>
    by_cases branch3 : s.mem.read64 (s.regs.regs 0#5 + 8#64) = 3#64
  all_goals
    simp (config := { dsimp := false, maxSteps := 5000 }) [instruction, cmp9, load9, save9, stateAt,
      Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, execLdr, execStr, execMoveWide,
      execLogicalImm, evalLogical, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, State.readReg, State.writeReg, State.readReg64,
      State.writeReg64, State.setPState, State.setPC, State.advancePC, State.setMem,
      RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, MemWidth.bytes,
      ptr, compare, addr, e.pc, stores, applyStores, errorStore, prefixStores, lifecycle, flags,
      stateOffset, errorOffset, flagsOffset, timerBase, BitVec.add_assoc, ConditionHolds,
      (show ∀ x, (AddWithCarry64 x 18446744073709551611#64 true).2.c = _ from compareCarry),
      (show ∀ x, (AddWithCarry64 x 18446744073709551612#64 true).2.z = _ from compareZero), rstate, rerror, rflags, wstate, werror, wflags, fstable, hc, *] at ⊢
  all_goals
    try (split <;> simp_all (config := {dsimp := false, maxSteps := 5000})
      [stateAt, BitVec.add_assoc])
  all_goals (try (constructor <;> first | rfl | (funext r; by_cases h : r = 9#5 <;> simp [h])))
  all_goals (try (funext r; by_cases h : r = 9#5 <;> simp [h]))

private def event (base : Word) (s : State) (i : Nat) : Event :=
  match i with
  | 0 => (addr base i, [(ptr s 0 + stateOffset, 8)], [])
  | 5 => (addr base i, [(ptr s 2, 8)], [])
  | 6 => (addr base i, [], [(ptr s 0 + errorOffset, 8)])
  | 8 => (addr base i, [], [(ptr s 0 + stateOffset, 8)])
  | 9 => (addr base i, [(ptr s 0 + flagsOffset, 8)], [])
  | 12 => (addr base i, [], [(ptr s 0 + flagsOffset, 8)])
  | _ => plain base i

private theorem fetchStep (base : Word) (s : State) (e : Entry base s)
    (i : Nat) (hi : i < 16) (j : Nat)
    (follows : (match i with
      | 2 => if 4 ≤ (lifecycle s).toNat then 14 else 3
      | 4 => if lifecycle s = 3 then 7 else 5
      | 13 => 16
      | 15 => 17
      | _ => i + 1) = j)
    (error : i = 6 → lifecycle s ≠ 3) {trace : List Event} {t : State}
    (rest : Fetched (program base) (stateAt base s j) trace t) :
    Fetched (program base) (stateAt base s i) (event base s i :: trace) t := by
  have pc : (stateAt base s i).pc = addr base i := by
    by_cases z : i = 0
    · subst i; simpa [stateAt, addr] using e.pc
    · simp [stateAt, z, show i ≠ 16 by omega, show i ≠ 17 by omega,
        State.setPC, State.writeReg64, State.setMem]
  have mem : (stateAt base s i).mem = applyStores s.mem (stores s i) := by
    by_cases z : i = 0 <;> simp [stateAt, z, State.setPC, State.writeReg64, State.setMem, stores, applyStores] <;> split <;> rfl
  have lifetime : (stateAt base s i).status = .Running := by
    have h : s.status = .Running := e.timer.running
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [stateAt, State.setPC, State.setMem, State.writeReg64, compare, State.setPState, h]
  have loaded : HasImage base (stateAt base s i).mem := by
    rw [mem]
    exact frameImage s.mem (stores s i) e.image (storeSep s e.codeConn i)
  let k : Fin words.length := ⟨i, hi⟩
  obtain ⟨aligned, exec, bytes⟩ := loaded k
  have instDecode : decode words[i]! = some (instruction i) := by
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have decoded : decode words[k.val] = some (instruction i) := by
    have here := getElem!_pos words i (show i < words.length from hi)
    exact (congrArg decode here).symm.trans instDecode
  have fetch : (program base).fetchMem (stateAt base s i).mem (stateAt base s i).pc = some (instruction i) := by
    rw [pc]
    simp only [program, Program.fetchMem, aligned, exec, bytes, decoded, Bool.not_true, if_false,
      ne_eq, not_true_eq_false, k]
    exact decoded
  have observed : observe (stateAt base s i) (instruction i) = event base s i := by
    rw [← show (stateAt base s i).pc = addr base i from pc] at *
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, instruction, event, plain,
        stateAt, State.setPC, State.writeReg64, State.setMem, compare, State.setPState,
        ptr, State.readReg64, RegFile.read, RegFile.write, addr, e.pc,
        load9, save9, cmp9, stateOffset, errorOffset, flagsOffset]
  have step := evalStep base s e i hi
  dsimp only at step
  rw [follows] at step
  rw [← observed]
  rw [← step error] at rest
  exact .next lifetime fetch rest

private theorem savedAt (base : Word) (s : State) (e : Entry base s) (i : Nat)
    (hi : i = 16 ∨ i = 17) : Saved s (stateAt base s i) := by
  have alive : s.status = .Running := e.timer.running
  rcases hi with rfl | rfl <;>
    simp [Saved, stateAt, State.setPC, State.setMem, State.writeReg64, State.setPState,
      compare, ptr, State.readReg64, RegFile.read, RegFile.write, ambient, alive] <;>
    intro r lo high <;>
    have h0 : r ≠ 0#5 := fun eq => by subst r; simp at lo
  all_goals
    have h9 : r ≠ 9#5 := fun eq => by subst r; simp at lo
    simp [h0, h9]

theorem prefix_equal : PrefixExpected := by
  intro base s e
  by_cases old : 4 ≤ (lifecycle s).toNat
  · let t := stateAt base s 17
    have done : Fetched (program base) t [] t := .done _
    have q15 := fetchStep base s e 15 (by decide) 17 rfl (by omega) done
    have q14 := fetchStep base s e 14 (by decide) 15 rfl (by omega) q15
    have q2 := fetchStep base s e 2 (by decide) 14 (by simp [old]) (by omega) q14
    have q1 := fetchStep base s e 1 (by decide) 2 rfl (by omega) q2
    have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
    refine ⟨t, ?_, savedAt base s e 17 (Or.inr rfl), ?_⟩
    · simpa [stateAt, frontTrace, event, old] using q0
    · simp [old, t, stateAt, State.setPC, State.setMem, State.writeReg64, State.setPState,
        compare, stores, applyStores, ptr, State.readReg64, RegFile.read, RegFile.write]
  · let t := stateAt base s 16
    have done : Fetched (program base) t [] t := .done _
    have q13 := fetchStep base s e 13 (by decide) 16 rfl (by omega) done
    have q12 := fetchStep base s e 12 (by decide) 13 rfl (by omega) q13
    have q11 := fetchStep base s e 11 (by decide) 12 rfl (by omega) q12
    have q10 := fetchStep base s e 10 (by decide) 11 rfl (by omega) q11
    have q9 := fetchStep base s e 9 (by decide) 10 rfl (by omega) q10
    have q8 := fetchStep base s e 8 (by decide) 9 rfl (by omega) q9
    have q7 := fetchStep base s e 7 (by decide) 8 rfl (by omega) q8
    refine ⟨t, ?_, savedAt base s e 16 (Or.inl rfl), ?_⟩
    · by_cases localClose : lifecycle s = 3#64
      · have q4 := fetchStep base s e 4 (by decide) 7 (by simp [localClose]) (by omega) q7
        have q3 := fetchStep base s e 3 (by decide) 4 rfl (by omega) q4
        have q2 := fetchStep base s e 2 (by decide) 3 (by simp [old]) (by omega) q3
        have q1 := fetchStep base s e 1 (by decide) 2 rfl (by omega) q2
        have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
        simpa [stateAt, frontTrace, event, old, localClose] using q0
      · have q6 := fetchStep base s e 6 (by decide) 7 rfl (fun _ => localClose) q7
        have q5 := fetchStep base s e 5 (by decide) 6 rfl (by omega) q6
        have q4 := fetchStep base s e 4 (by decide) 5 (by simp [localClose]) (by omega) q5
        have q3 := fetchStep base s e 3 (by decide) 4 rfl (by omega) q4
        have q2 := fetchStep base s e 2 (by decide) 3 (by simp [old]) (by omega) q3
        have q1 := fetchStep base s e 1 (by decide) 2 rfl (by omega) q2
        have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
        simpa [stateAt, frontTrace, event, old, localClose] using q0
    · simp [old, t, stateAt, State.setPC, State.setMem, State.writeReg64, State.setPState,
        compare, stores, prefixMemory, ptr, State.readReg64, RegFile.read, RegFile.write]

end Quic.ConnDrain.ARM64

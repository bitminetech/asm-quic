import Expected.QuicConnCloseARM64
import Proofs.QuicCloseTimerARM64Prefix

namespace Quic.ConnClose.ARM64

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

private def stores (s : State) (i : Nat) : List (Word × Word) :=
  if i < 5 ∨ i = 16 ∨ i = 17 ∨ i = 19 then []
  else if i < 9 then errorStores s
  else if i ≤ 10 then errorStores s ++ reasonStores s
  else if i < 15 then errorStores s ++ reasonStores s ++ [(ptr s 0 + stateOffset, 3)]
  else prefixStores s

private def stateAt (base : Word) (s : State) (i : Nat) : State :=
  if i = 0 then s
  else
    let t := if i ≤ 1 then s else compare s (lifecycle s) 3
    let v := if i ≤ 3 ∨ i = 16 ∨ i = 17 ∨ i = 19 then lifecycle s
      else if i ≤ 5 then s.mem.read64 (ptr s 2)
      else if i ≤ 7 then priorReason s
      else if i = 8 then s.mem.read64 (ptr s 3)
      else if i = 9 then if priorReason s = 0#64 then s.mem.read64 (ptr s 3) else priorReason s
      else if i ≤ 11 then 3
      else if i = 12 then flags s
      else if i = 13 then flags s ||| 512
      else flags s ||| 516
    let t := (t.writeReg64 (.gpr 9) v).setMem (applyStores s.mem (stores s i))
    let t := if i = 17 ∨ i = 19 then t.writeReg64 .x0 0 else t
    t.setPC (if i = 18 then timerBase base else if i = 19 then ptr s 30 else addr base i)

private def load9 (r : BitVec 5) (d : Word) : Instr :=
  .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr r) d)

private def save9 (d : Word) : Instr :=
  .str .X64 (.gpr 9) (.Offset (.gpr 0) d)

private def cmp9 (v : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr (.gpr 9) v false

private def instruction : Nat → Instr
  | 0 => load9 0 8
  | 1 => cmp9 3
  | 2 => .bCond .CS 56
  | 3 => load9 2 0
  | 4 => save9 80
  | 5 => load9 0 88
  | 6 => .cbz .W64 true (.gpr 9) 12
  | 7 => load9 3 0
  | 8 => save9 88
  | 9 => .moveWide .W64 .MOVZ (.gpr 9) 3 0
  | 10 => save9 8
  | 11 => load9 0 72
  | 12 => .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 512
  | 13 => .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 4
  | 14 => save9 72
  | 15 => .b 196
  | 16 => .moveWide .W64 .MOVZ (.gpr 0) 0 0
  | _ => .ret (.gpr 30)

private def following (s : State) : Nat → Nat
  | 2 => if 3 ≤ (lifecycle s).toNat then 16 else 3
  | 6 => if priorReason s = 0#64 then 7 else 9
  | 15 => 18
  | 17 => 19
  | i => i + 1

private theorem choices {i : Nat} (h : i < 18) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
    i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 := by omega

private theorem storeSep {b n} (s : State) (h : apart b n (ptr s 0) connectionSize)
    (i : Nat) : ∀ st ∈ stores s i, apart b n st.1 8 := by
  have separated (k : Nat) (hk : k + 8 ≤ connectionSize) :
      apart b n (ptr s 0 + BitVec.ofNat 64 k) 8 := by
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := k) (m := n) (n := 8) (by omega) hk
  intro w hw
  by_cases zero : priorReason s = 0#64
  all_goals
    unfold stores at hw
    split at hw
    · simp at hw
    · split at hw
      · simp [errorStores] at hw
        subst w
        exact separated 80 (by decide)
      · split at hw
        · simp [errorStores, reasonStores, zero] at hw
          rcases hw with rfl | rfl <;> first | exact separated 80 (by decide) | exact separated 88 (by decide)
        · split at hw
          · simp [errorStores, reasonStores, zero] at hw
            rcases hw with rfl | rfl | rfl <;>
              first | exact separated 80 (by decide) | exact separated 88 (by decide) | exact separated 8 (by decide)
          · simp [prefixStores, errorStores, reasonStores, zero] at hw
            rcases hw with rfl | rfl | rfl | rfl <;>
              first | exact separated 80 (by decide) | exact separated 88 (by decide) |
                      exact separated 8 (by decide) | exact separated 72 (by decide)

theorem readStable (m : Memory) (w : List (Word × Word)) (a : Word)
    (apartStores : ∀ st ∈ w, apart a 8 st.1 8) :
    (applyStores m w).read64 a = m.read64 a := by
  induction w generalizing m with
  | nil => rfl
  | cons hd tl ih =>
    simp only [applyStores, List.foldl_cons]
    exact (ih _ (fun st mem => apartStores st (by simp [mem]))).trans
      (write64_readOutside _ _ _ _ (apartStores hd (by simp)))

private theorem  compareCarry (x : Word) :
    (AddWithCarry64 x (~~~3) true).2.c = decide (3 ≤ x.toNat) := by
  change (1#65 + ((~~~(3#64)).setWidth 65 + x.setWidth 65)).msb = _
  rw [BitVec.msb_eq_decide]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth]
  have bound := x.isLt
  change decide (2^64 ≤ (1 + ((2^64 - 4 + x.toNat % 2^65) % 2^65)) % 2^65) = _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem readFlagsStable (s : State) :
    (applyStores s.mem (stores s 11)).read64 (ptr s 0 + flagsOffset) = flags s := by
  apply readStable
  intro w hw
  by_cases z : priorReason s = 0#64
  · simp [stores, errorStores, reasonStores, z] at hw
    rcases hw with rfl | rfl | rfl
    · exact separateOffset (i := 72) (j := 80) _ (by decide) (by decide)
    · exact separateOffset (i := 72) (j := 88) _ (by decide) (by decide)
    · exact apartSymm (separateOffset (i := 8) (j := 72) _ (by decide) (by decide))
  · simp [stores, errorStores, reasonStores, z] at hw
    rcases hw with rfl | rfl
    · exact separateOffset (i := 72) (j := 80) _ (by decide) (by decide)
    · exact apartSymm (separateOffset (i := 8) (j := 72) _ (by decide) (by decide))

private theorem evalStep (base : Word) (s : State) (e : Entry base s)
    (i : Nat) (hi : i < 18) (hc : i = 8 → priorReason s = 0#64) :
    (program base).evalInst (instruction i) (stateAt base s i) =
      stateAt base s (following s i) := by
  have rstate := e.readState
  have rerror := e.readError
  have rreason := frameRead s.mem (stores s 7) _ 8 e.readReason
  have rprior := frameRead s.mem (stores s 5) _ 8 e.readPriorReason
  have priorStable := write64_readOutside s.mem (ptr s 0 + errorOffset)
    (ptr s 0 + reasonOffset) (s.mem.read64 (ptr s 2))
    (apartSymm (separateOffset (i := 80) (j := 88) _ (by decide) (by decide)))
  have reasonStable := readStable s.mem (stores s 7) (ptr s 3)
    (storeSep s e.reasonConn 7)
  have rflags := frameRead s.mem (stores s 11) _ 8 e.readFlags
  have wstate := (statePerm (stores s 10) s.mem _ 8).trans e.writeState
  have werror := (statePerm (stores s 4) s.mem _ 8).trans e.writeError
  have wreason := (statePerm (stores s 8) s.mem _ 8).trans e.writeReason
  have fstable := readFlagsStable s
  have wflags := (statePerm (stores s 14) s.mem _ 8).trans e.writeFlags
  have orFlags : (flags s ||| 512) ||| 4 = flags s ||| 516 := by
    rw [BitVec.or_assoc]
    rfl
  rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  case' inr.inr.inl =>
    by_cases old : 3 ≤ (lifecycle s).toNat
  case' inr.inr.inr.inr.inr.inr.inl =>
    by_cases zero : priorReason s = 0#64
  case' inr.inr.inr.inr.inr.inr.inr.inr.inl =>
    have zero := hc rfl
  all_goals
    simp [stores, errorStores, reasonStores, prefixStores, applyStores, lifecycle, flags, ptr,
      priorReason, State.readReg64, RegFile.read, stateOffset, flagsOffset, errorOffset, reasonOffset] at rstate rerror rreason rprior priorStable reasonStable rflags wstate werror wreason fstable wflags orFlags
  all_goals try simp [lifecycle, priorReason, ptr, State.readReg64, RegFile.read, stateOffset, reasonOffset] at old
  all_goals try simp [priorReason, ptr, State.readReg64, RegFile.read, reasonOffset] at zero
  all_goals
    simp (config := {dsimp := false, maxSteps := 10000}) [instruction, following, cmp9, load9, save9, stateAt,
      Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, execLdr, execStr, execMoveWide,
      execLogicalImm, evalLogical, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, State.readReg, State.writeReg, State.readReg64,
      State.writeReg64, State.setPState, State.setPC, State.advancePC, State.setMem,
      RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, MemWidth.bytes,
      ptr, compare, addr, e.pc, stores, applyStores, errorStores, reasonStores, prefixStores, lifecycle, flags,
      priorReason, stateOffset, errorOffset, reasonOffset, flagsOffset, timerBase, BitVec.add_assoc, ConditionHolds, Nat.not_le.mpr,
      (show ∀ x, (AddWithCarry64 x 18446744073709551612#64 true).2.c = _ from compareCarry), *]
  all_goals
    try (split <;> simp_all (config := {dsimp := false, maxSteps := 5000}) [BitVec.add_assoc])
  all_goals
    try (constructor <;> first | rfl | (funext r; by_cases h : r = 9#5 <;> simp [h]))
  all_goals
    try (funext r; by_cases h : r = 9#5 <;> simp [h])

private def event (base : Word) (s : State) (i : Nat) : Event :=
  match i with
  | 0 => (addr base i, [(ptr s 0 + stateOffset, 8)], [])
  | 3 => (addr base i, [(ptr s 2, 8)], [])
  | 4 => (addr base i, [], [(ptr s 0 + errorOffset, 8)])
  | 5 => (addr base i, [(ptr s 0 + reasonOffset, 8)], [])
  | 7 => (addr base i, [(ptr s 3, 8)], [])
  | 8 => (addr base i, [], [(ptr s 0 + reasonOffset, 8)])
  | 10 => (addr base i, [], [(ptr s 0 + stateOffset, 8)])
  | 11 => (addr base i, [(ptr s 0 + flagsOffset, 8)], [])
  | 14 => (addr base i, [], [(ptr s 0 + flagsOffset, 8)])
  | _ => plain base i

private theorem fetchStep (base : Word) (s : State) (e : Entry base s)
    (i : Nat) (hi : i < 18) (j : Nat)
    (follows : following s i = j)
    (reason : i = 8 → priorReason s = 0#64) {trace : List Event} {t : State}
    (rest : Fetched (program base) (stateAt base s j) trace t) :
    Fetched (program base) (stateAt base s i) (event base s i :: trace) t := by
  have pc : (stateAt base s i).pc = addr base i := by
    by_cases z : i = 0
    · subst i; simpa [stateAt, addr] using e.pc
    · simp [stateAt, z, show i ≠ 18 by omega, show i ≠ 19 by omega,
        State.setPC, State.writeReg64, State.setMem]
  have mem : (stateAt base s i).mem = applyStores s.mem (stores s i) := by
    by_cases z : i = 0 <;> simp [stateAt, z, State.setPC, State.writeReg64, State.setMem, stores, applyStores] <;> split <;> rfl
  have lifetime : (stateAt base s i).status = .Running := by
    have h : s.status = .Running := e.timer.running
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [stateAt, State.setPC, State.setMem, State.writeReg64, compare, State.setPState, h]
  have loaded : HasImage base (stateAt base s i).mem := by
    rw [mem]
    exact frameImage s.mem (stores s i) e.image (storeSep s e.codeConn i)
  let k : Fin words.length := ⟨i, hi⟩
  obtain ⟨aligned, exec, bytes⟩ := loaded k
  have instDecode : decode words[i]! = some (instruction i) := by
    rcases choices hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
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
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [observe, Quic.PTOPeriodUncapped.ARM64.observe, instruction, event, plain,
        stateAt, State.setPC, State.writeReg64, State.setMem, compare, State.setPState,
        ptr, State.readReg64, RegFile.read, RegFile.write, addr, e.pc,
        load9, save9, cmp9, stateOffset, errorOffset, reasonOffset, flagsOffset]
  have step := evalStep base s e i hi
  rw [follows] at step
  rw [← observed]
  rw [← step reason] at rest
  exact .next lifetime fetch rest

private theorem savedAt (base : Word) (s : State) (e : Entry base s) (i : Nat)
    (hi : i = 18 ∨ i = 19) : Saved s (stateAt base s i) := by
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
  by_cases old : 3 ≤ (lifecycle s).toNat
  · let t := stateAt base s 19
    have done : Fetched (program base) t [] t := .done _
    have q17 := fetchStep base s e 17 (by decide) 19 rfl (by omega) done
    have q16 := fetchStep base s e 16 (by decide) 17 rfl (by omega) q17
    have q2 := fetchStep base s e 2 (by decide) 16 (by simp [following, old]) (by omega) q16
    have q1 := fetchStep base s e 1 (by decide) 2 rfl (by omega) q2
    have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
    refine ⟨t, ?_, savedAt base s e 19 (Or.inr rfl), ?_⟩
    · simpa [stateAt, frontTrace, event, old] using q0
    · simp [old, t, stateAt, State.setPC, State.setMem, State.writeReg64, State.setPState,
        compare, stores, applyStores, ptr, State.readReg64, RegFile.read, RegFile.write]
  · let t := stateAt base s 18
    have done : Fetched (program base) t [] t := .done _
    have q15 := fetchStep base s e 15 (by decide) 18 rfl (by omega) done
    have q14 := fetchStep base s e 14 (by decide) 15 rfl (by omega) q15
    have q13 := fetchStep base s e 13 (by decide) 14 rfl (by omega) q14
    have q12 := fetchStep base s e 12 (by decide) 13 rfl (by omega) q13
    have q11 := fetchStep base s e 11 (by decide) 12 rfl (by omega) q12
    have q10 := fetchStep base s e 10 (by decide) 11 rfl (by omega) q11
    have q9 := fetchStep base s e 9 (by decide) 10 rfl (by omega) q10
    refine ⟨t, ?_, savedAt base s e 18 (Or.inl rfl), ?_⟩
    · by_cases zero : priorReason s = 0#64
      · have q8 := fetchStep base s e 8 (by decide) 9 rfl (fun _ => zero) q9
        have q7 := fetchStep base s e 7 (by decide) 8 rfl (by omega) q8
        have q6 := fetchStep base s e 6 (by decide) 7 (by simp [following, zero]) (by omega) q7
        have q5 := fetchStep base s e 5 (by decide) 6 rfl (by omega) q6
        have q4 := fetchStep base s e 4 (by decide) 5 rfl (by omega) q5
        have q3 := fetchStep base s e 3 (by decide) 4 rfl (by omega) q4
        have q2 := fetchStep base s e 2 (by decide) 3 (by simp [following, old]) (by omega) q3
        have q1 := fetchStep base s e 1 (by decide) 2 rfl (by omega) q2
        have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
        simpa [stateAt, frontTrace, event, old, zero] using q0
      · have q6 := fetchStep base s e 6 (by decide) 9 (by simp [following, zero]) (by omega) q9
        have q5 := fetchStep base s e 5 (by decide) 6 rfl (by omega) q6
        have q4 := fetchStep base s e 4 (by decide) 5 rfl (by omega) q5
        have q3 := fetchStep base s e 3 (by decide) 4 rfl (by omega) q4
        have q2 := fetchStep base s e 2 (by decide) 3 (by simp [following, old]) (by omega) q3
        have q1 := fetchStep base s e 1 (by decide) 2 rfl (by omega) q2
        have q0 := fetchStep base s e 0 (by decide) 1 rfl (by omega) q1
        simpa [stateAt, frontTrace, event, old, zero] using q0
    · simp [old, t, stateAt, State.setPC, State.setMem, State.writeReg64, State.setPState,
        compare, stores, prefixMemory, ptr, State.readReg64, RegFile.read, RegFile.write]

end Quic.ConnClose.ARM64

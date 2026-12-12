import Proofs.QuicRangesAddARM64PublicBytes
import Proofs.QuicRangesAddARM64Alignment
import Proofs.QuicRangesAddBaseline

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Event Load)
open Quic.CrxTouches.Registered (Chain Obs)

/-- At each instruction only registers defined on every incoming path may be used. -/
private def sameRegisters (site : Nat) (s t : State) : Prop :=
  reg s 0 = reg t 0 ∧ reg s 1 = reg t 1 ∧ reg s 30 = reg t 30 ∧
  ((9 ≤ site ∧ site ≤ 87 ∨ 90 ≤ site) → reg s 2 = reg t 2) ∧
  ((6 ≤ site ∧ site ≤ 87 ∨ 90 ≤ site) → reg s 3 = reg t 3) ∧
  ((13 ≤ site ∧ site ≤ 87 ∨ 90 ≤ site) → reg s 4 = reg t 4) ∧
  ((14 ≤ site ∧ site ≤ 87 ∨ 90 ≤ site) → reg s 5 = reg t 5) ∧
  (1 ≤ site → reg s 6 = reg t 6) ∧
  ((22 ≤ site ∧ site ≤ 39 ∨ 48 ≤ site ∧ site ≤ 51 ∨ 58 ≤ site ∧ site ≤ 82) →
    reg s 7 = reg t 7) ∧
  ((17 ≤ site ∧ site ≤ 39 ∨ 49 ≤ site ∧ site ≤ 51 ∨ 61 ≤ site ∧ site ≤ 82) →
    reg s 8 = reg t 8) ∧
  (2 ≤ site → s.pstate = t.pstate)

private def atInstruction (base : Word) (site : Nat) (s : State) : Prop :=
  s.pc = base + BitVec.ofNat 64 (4 * site)

private def sameOnPath (base : Word) (s t : State) : Prop :=
  s.pc = t.pc ∧
  (∀ site < words.length, atInstruction base site s → sameRegisters site s t)

private def sameOnReturn (cont : Word) (s t : State) : Prop :=
  s.pc = cont ∧ t.pc = cont

private def agreementReads (allowed : Word → Prop) (inst : Instr) (s : State) : Prop :=
  ∀ e ∈ (observe inst s).data, e.kind = .read → ∀ i < e.width,
    allowed (e.address + BitVec.ofNat 64 i)

private def PairCheck (site : Nat) (bound : site < words.length) : Prop :=
  ∀ (base cont : Word) (s t : State) (allowed : Word → Prop) (inst : Instr),
    decode words[site] = some inst →
    atInstruction base site s → s.pc = t.pc →
    reg s 30 = cont → reg t 30 = cont →
    sameRegisters site s t →
    AgreesAt s.mem t.mem allowed → agreementReads allowed inst s →
    ((program base).evalInst inst s).status = .Running →
    ((program base).evalInst inst t).status = .Running →
    let next := (program base).evalInst inst s
    let other := (program base).evalInst inst t
    observe inst s = observe inst t ∧ reg next 30 = cont ∧ reg other 30 = cont ∧
      AgreesAt next.mem other.mem allowed ∧
      (sameOnReturn cont next other ∨ sameOnPath base next other)

private theorem write8_agrees {left right : Memory} {allowed : Word → Prop}
    (same : AgreesAt left right allowed) (a : Word) (b : BitVec 8) :
    AgreesAt (left.write8 a b) (right.write8 a b) allowed := by
  intro p hp
  by_cases hit : p = a
  · subst p
    simp [Memory.write8, Memory.read8]
  · simpa only [Memory.write8, Memory.read8, if_neg hit] using same p hp

private theorem write_agrees {left right : Memory} {allowed : Word → Prop}
    (same : AgreesAt left right allowed) (width : MemWidth) (a b : Word) :
    AgreesAt (left.writeSized width a b) (right.writeSized width a b) allowed := by
  cases width <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64]
  all_goals repeat apply write8_agrees
  all_goals exact same

private theorem read8_agrees {left right : Memory} {allowed : Word → Prop}
    (same : AgreesAt left right allowed) (a : Word)
    (all : ∀ i < 1, allowed (a + BitVec.ofNat 64 i)) :
    left.readSized .B8 false a = right.readSized .B8 false a := by
  have byte : allowed a := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      using all 0 (by decide)
  unfold Memory.readSized
  rw [same _ byte]

private theorem read64_agrees {left right : Memory} {allowed : Word → Prop}
    (same : AgreesAt left right allowed) (a : Word)
    (all : ∀ i < 8, allowed (a + BitVec.ofNat 64 i)) :
    left.readSized .X64 false a = right.readSized .X64 false a := by
  have bytes (i : Nat) (within : i < 8) :=
    same (a + BitVec.ofNat 64 i) (all i within)
  simp only [Memory.readSized, Memory.read64]
  rw [bytes 0 (by decide),
    bytes 1 (by decide), bytes 2 (by decide), bytes 3 (by decide), bytes 4 (by decide),
    bytes 5 (by decide), bytes 6 (by decide), bytes 7 (by decide)]

private theorem add_result (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64]
  bv_omega

private theorem sub_result (a b : Word) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64]
  bv_omega

private theorem unique_site {base : Word} {s : State} {i j : Nat}
    (iBound : i < words.length) (jBound : j < words.length)
    (atI : atInstruction base i s) (atJ : atInstruction base j s) : i = j := by
  have size : words.length = 92 := by decide +kernel
  unfold atInstruction at atI atJ
  have eq := atI.symm.trans atJ
  have wordsEq : BitVec.ofNat 64 (4 * i) = BitVec.ofNat 64 (4 * j) := by bv_omega
  have natEq := congrArg BitVec.toNat wordsEq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4*i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4*j < 2^64 by omega)] at natEq
  omega

set_option hygiene false in
local macro "pair_at" site:num ins:term : tactic =>
  `(tactic| (
    intro base cont s t allowed inst fetched pc samePC linkS linkT keep mem reads runS runT
    have decoded : decode (words.getD $site 0) = some $ins := by decide +kernel
    change decode (words.getD $site 0) = some inst at fetched
    rw [decoded] at fetched
    obtain rfl := Option.some.inj fetched
    clear fetched decoded
    dsimp only
    simp (config := { decide := true }) only [sameRegisters, and_true, true_and,
      true_implies, false_implies, false_or, or_false, and_false, false_and] at keep))

set_option hygiene false in
local macro "follow_pair" target:num : tactic =>
  `(tactic| (
    refine .inr ⟨?_, ?_⟩
    · simp only [State.advancePC, State.setPC, State.writeReg, State.writeReg64,
        State.setPState, State.setMem, samePC]
    · intro i bound ptr
      have same : i = $target := by
        apply unique_site bound (by decide +kernel) ptr
        simp only [atInstruction, State.advancePC, State.setPC, State.writeReg,
          State.writeReg64, State.setPState, State.setMem]
        rw [show s.pc = _ from pc, BitVec.add_assoc]
        apply congrArg (fun v : Word => base + v)
        decide +kernel
      subst i
      simp (config := { decide := true }) only [sameRegisters, and_true, true_and,
        true_implies, false_implies, false_or, or_false, and_false, false_and]
      simp only [reg, State.advancePC, State.setPC, State.setPState, State.setMem,
        State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
        reduceCtorEq, BitVec.reduceEq, if_false, if_true] at keep ⊢
      clear pc samePC reads runS runT linkS linkT mem ptr bound
      first | exact keep | grind only))

set_option hygiene false in
local macro "same_observe_scalar" : tactic =>
  `(tactic| (
    simp only [observe, samePC]))

set_option hygiene false in
local macro "eval_scalar_pair" : tactic =>
  `(tactic| (
    simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
      execLogicalShift, execCondSelect, execBitfield, execMoveWide, evalAddSub, evalLogical,
      shiftVal, shift64, State.readReg, State.writeReg, add_result, sub_result,
      Bool.false_eq_true, Bool.true_eq, if_true, if_false, BitVec.shiftLeft_zero, BitVec.zero_or]))

set_option hygiene false in
local macro "pair_scalar" site:num ins:term "=>" next:num : tactic =>
  `(tactic| (
    pair_at $site $ins
    eval_scalar_pair
    refine ⟨by same_observe_scalar, linkS, linkT, mem, ?_⟩
    follow_pair $next))

set_option hygiene false in
local macro "permit_pair_memory" : tactic =>
  `(tactic| (
    simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.not_true,
      Bool.false_eq_true, if_false] at runS runT ⊢
    split at runS <;> rename_i permS
    all_goals first | contradiction | skip
    split at runT <;> rename_i permT
    all_goals first | contradiction | skip
    simp only [permS, permT, Bool.false_eq_true, if_false]))

set_option hygiene false in
local macro "pair_load" site:num ins:term "using" width:term "," addr:term "=>" next:num : tactic =>
  `(tactic| (
    pair_at $site $ins
    have eaEq : (evalAddrMode s $addr).1 = (evalAddrMode t $addr).1 := by
      simp only [evalAddrMode, reg, State.readReg64, RegFile.read] at keep ⊢
      grind only
    have values : s.mem.readSized $width false (evalAddrMode s $addr).1 =
        t.mem.readSized $width false (evalAddrMode t $addr).1 := by
      rw [← eaEq]
      first | apply read8_agrees mem | apply read64_agrees mem
      intro i within
      exact reads ⟨.read, (evalAddrMode s $addr).1, MemWidth.bytes $width⟩
        (by simp only [observe, List.mem_singleton]) rfl i within
    have seen : observe $ins s = observe $ins t := by simp only [observe, samePC, eaEq]
    permit_pair_memory
    refine ⟨seen, linkS, linkT, mem, ?_⟩
    simp only [evalAddrMode, State.readReg64, RegFile.read] at values
    follow_pair $next))

set_option hygiene false in
local macro "pair_store" site:num ins:term "using" width:term "," src:term "," addr:term "=>" next:num : tactic =>
  `(tactic| (
    pair_at $site $ins
    have eaEq : (evalAddrMode s $addr).1 = (evalAddrMode t $addr).1 := by
      simp only [evalAddrMode, reg, State.readReg64, RegFile.read] at keep ⊢
      grind only
    have dataEq : s.readReg64 $src = t.readReg64 $src := by
      simp only [reg, State.readReg64, RegFile.read] at keep ⊢
      grind only
    have seen : observe $ins s = observe $ins t := by simp only [observe, samePC, eaEq]
    permit_pair_memory
    refine ⟨seen, linkS, linkT, ?_, ?_⟩
    · change AgreesAt
        (s.mem.writeSized $width (evalAddrMode s $addr).1 (s.readReg64 $src))
        (t.mem.writeSized $width (evalAddrMode t $addr).1 (t.readReg64 $src)) allowed
      rw [← eaEq, dataEq]
      exact write_agrees mem $width _ _
    · follow_pair $next))

private theorem branchCondition {base : Word} {s t : State} {off : Word}
    (pc : s.pc = t.pc) (target : Nat) (inside : target < words.length)
    (take : s.pc + off = base + BitVec.ofNat 64 (4*target))
    (same : sameRegisters target s t) :
    sameOnPath base (s.setPC (s.pc+off)) (t.setPC (t.pc+off)) := by
  refine ⟨?_, ?_⟩
  · simp only [State.setPC, pc]
  · intro i bound ptr
    have atTarget : atInstruction base target (s.setPC (s.pc+off)) := take
    have eq := unique_site bound inside ptr atTarget
    subst i
    exact same

private theorem branchOutcome (base cont : Word) (s t : State) (off : Word)
    (allowed : Word → Prop) (linkS : reg s 30 = cont) (linkT : reg t 30 = cont)
    (samePC : s.pc = t.pc) (agree : AgreesAt s.mem t.mem allowed)
    (next : sameOnPath base (s.setPC (s.pc+off)) (t.setPC (t.pc+off))) :
    let u := (program base).evalInst (.b off) s
    let v := (program base).evalInst (.b off) t
    observe (.b off) s = observe (.b off) t ∧ reg u 30 = cont ∧ reg v 30 = cont ∧
      AgreesAt u.mem v.mem allowed ∧ (sameOnReturn cont u v ∨ sameOnPath base u v) :=
  ⟨by simp only [observe, samePC], linkS, linkT, agree, .inr next⟩

set_option hygiene false in
local macro "pair_branch" site:num offset:term "=>" next:num : tactic =>
  `(tactic| (
    pair_at $site (.b $offset)
    have take : s.pc + $offset = base + BitVec.ofNat 64 (4*$next) := by
      rw [show s.pc = _ from pc, BitVec.add_assoc]
      rfl
    have keepNext : sameRegisters $next s t := by
      simp (config := { decide := true }) only [sameRegisters, and_true, true_and,
        true_implies, false_implies, false_or, or_false, and_false, false_and]
      clear reads runS runT pc samePC linkS linkT mem take
      grind only
    have next := branchCondition samePC $next (by decide +kernel) take keepNext
    exact branchOutcome base cont s t $offset allowed linkS linkT samePC mem next))

set_option hygiene false in
local macro "pair_conditional" site:num ins:term "=>" taken:num fallthrough:num : tactic =>
  `(tactic| (
    pair_at $site $ins
    have flags : s.pstate = t.pstate := by grind only
    refine ⟨by same_observe_scalar, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Program.evalInst, execInstWithSvc, flags]
    all_goals split
    · exact linkS
    · exact linkS
    · exact linkT
    · exact linkT
    · exact mem
    · exact mem
    · follow_pair $taken
    · follow_pair $fallthrough))

set_option hygiene false in
local macro "pair_return" site:num ins:term : tactic =>
  `(tactic| (
    pair_at $site $ins
    exact ⟨by same_observe_scalar, linkS, linkT, mem, .inl ⟨linkS,linkT⟩⟩))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem pair_check_part_1 (n : Nat) (inside : n < 23)
    (bound : n < words.length) : PairCheck (n) bound :=
  match n, inside, bound with
  | 0, _, _ => by pair_load 0 (.ldr .W64 .X64 false (.gpr 6) (.Offset (.gpr 1) 16)) using .X64, (.Offset (.gpr 1) 16) => 1
  | 1, _, _ => by pair_scalar 1 (.addSubImm .W64 .SUBS .xzr (.gpr 6) 4 false) => 2
  | 2, _, _ => by pair_conditional 2 (.bCond .EQ 12) => 5 3
  | 3, _, _ => by pair_scalar 3 (.addSubImm .W64 .SUBS .xzr (.gpr 6) 6 false) => 4
  | 4, _, _ => by pair_conditional 4 (.bCond .NE 336) => 88 5
  | 5, _, _ => by pair_load 5 (.ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 0) 0)) using .B8, (.Offset (.gpr 0) 0) => 6
  | 6, _, _ => by pair_scalar 6 (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 6) .LSL 0) => 7
  | 7, _, _ => by pair_conditional 7 (.bCond .HI 324) => 88 8
  | 8, _, _ => by pair_load 8 (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 1) 8)) using .X64, (.Offset (.gpr 1) 8) => 9
  | 9, _, _ => by pair_load 9 (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) using .X64, (.Offset (.gpr 1) 0) => 10
  | 10, _, _ => by pair_scalar 10 (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 2) .LSL 0) => 11
  | 11, _, _ => by pair_conditional 11 (.bCond .HI 308) => 88 12
  | 12, _, _ => by pair_scalar 12 (.addSubImm .W64 .ADD (.gpr 4) (.gpr 0) 8 false) => 13
  | 13, _, _ => by pair_scalar 13 (.addSubShift .W64 .ADD (.gpr 5) (.gpr 4) (.gpr 3) .LSL 4) => 14
  | 14, _, _ => by pair_scalar 14 (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0) => 15
  | 15, _, _ => by pair_conditional 15 (.bCond .EQ 100) => 40 16
  | 16, _, _ => by pair_load 16 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 4) 8)) using .X64, (.Offset (.gpr 4) 8) => 17
  | 17, _, _ => by pair_scalar 17 (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 1) .LSL 0) => 18
  | 18, _, _ => by pair_conditional 18 (.bCond .CS 12) => 21 19
  | 19, _, _ => by pair_scalar 19 (.addSubImm .W64 .ADD (.gpr 4) (.gpr 4) 16 false) => 20
  | 20, _, _ => by pair_branch 20 (-24) => 14
  | 21, _, _ => by pair_load 21 (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 4) 0)) using .X64, (.Offset (.gpr 4) 0) => 22
  | 22, _, _ => by pair_scalar 22 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 2) .LSL 0) => 23
  | n + 23, outside, _ => False.elim (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem pair_check_part_2 (n : Nat) (inside : n < 23)
    (bound : n + 23 < words.length) : PairCheck (n + 23) bound :=
  match n, inside, bound with
  | 0, _, _ => by pair_conditional 23 (.bCond .HI 68) => 40 24
  | 1, _, _ => by pair_scalar 24 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 1) .LSL 0) => 25
  | 2, _, _ => by pair_scalar 25 (.condSelect .W64 .CSEL (.gpr 1) (.gpr 7) (.gpr 1) .CC) => 26
  | 3, _, _ => by pair_scalar 26 (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) => 27
  | 4, _, _ => by pair_scalar 27 (.condSelect .W64 .CSEL (.gpr 2) (.gpr 8) (.gpr 2) .HI) => 28
  | 5, _, _ => by pair_scalar 28 (.addSubImm .W64 .ADD (.gpr 6) (.gpr 4) 16 false) => 29
  | 6, _, _ => by pair_scalar 29 (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 5) .LSL 0) => 30
  | 7, _, _ => by pair_conditional 30 (.bCond .EQ 152) => 68 31
  | 8, _, _ => by pair_load 31 (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 6) 0)) using .X64, (.Offset (.gpr 6) 0) => 32
  | 9, _, _ => by pair_scalar 32 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 2) .LSL 0) => 33
  | 10, _, _ => by pair_conditional 33 (.bCond .HI 140) => 68 34
  | 11, _, _ => by pair_load 34 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 8)) using .X64, (.Offset (.gpr 6) 8) => 35
  | 12, _, _ => by pair_scalar 35 (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) => 36
  | 13, _, _ => by pair_scalar 36 (.condSelect .W64 .CSEL (.gpr 2) (.gpr 8) (.gpr 2) .HI) => 37
  | 14, _, _ => by pair_scalar 37 (.addSubImm .W64 .ADD (.gpr 6) (.gpr 6) 16 false) => 38
  | 15, _, _ => by pair_scalar 38 (.addSubImm .W64 .SUB (.gpr 3) (.gpr 3) 1 false) => 39
  | 16, _, _ => by pair_branch 39 (-40) => 29
  | 17, _, _ => by pair_scalar 40 (.addSubShift .W64 .SUBS .xzr (.gpr 3) (.gpr 6) .LSL 0) => 41
  | 18, _, _ => by pair_conditional 41 (.bCond .EQ 44) => 52 42
  | 19, _, _ => by pair_scalar 42 (.addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false) => 43
  | 20, _, _ => by pair_scalar 43 (.logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 5) .LSL 0) => 44
  | 21, _, _ => by pair_scalar 44 (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 4) .LSL 0) => 45
  | 22, _, _ => by pair_conditional 45 (.bCond .EQ 152) => 83 46
  | n + 23, outside, _ => False.elim (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem pair_check_part_3 (n : Nat) (inside : n < 23)
    (bound : n + 46 < words.length) : PairCheck (n + 46) bound :=
  match n, inside, bound with
  | 0, _, _ => by pair_scalar 46 (.addSubImm .W64 .SUB (.gpr 6) (.gpr 6) 16 false) => 47
  | 1, _, _ => by pair_load 47 (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 6) 0)) using .X64, (.Offset (.gpr 6) 0) => 48
  | 2, _, _ => by pair_load 48 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 8)) using .X64, (.Offset (.gpr 6) 8) => 49
  | 3, _, _ => by pair_store 49 (.str .X64 (.gpr 7) (.Offset (.gpr 6) 16)) using .X64, (.gpr 7), (.Offset (.gpr 6) 16) => 50
  | 4, _, _ => by pair_store 50 (.str .X64 (.gpr 8) (.Offset (.gpr 6) 24)) using .X64, (.gpr 8), (.Offset (.gpr 6) 24) => 51
  | 5, _, _ => by pair_branch 51 (-28) => 44
  | 6, _, _ => by pair_scalar 52 (.addSubImm .W64 .SUBS .xzr (.gpr 6) 4 false) => 53
  | 7, _, _ => by pair_conditional 53 (.bCond .NE 148) => 90 54
  | 8, _, _ => by pair_scalar 54 (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0) => 55
  | 9, _, _ => by pair_conditional 55 (.bCond .NE 8) => 57 56
  | 10, _, _ => by pair_scalar 56 (.addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 16 false) => 57
  | 11, _, _ => by pair_load 57 (.ldr .W64 .X64 false (.gpr 7) (.UnscaledOffset (.gpr 5) (-16))) using .X64, (.UnscaledOffset (.gpr 5) (-16)) => 58
  | 12, _, _ => by pair_scalar 58 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 1) .LSL 0) => 59
  | 13, _, _ => by pair_scalar 59 (.condSelect .W64 .CSEL (.gpr 1) (.gpr 7) (.gpr 1) .CC) => 60
  | 14, _, _ => by pair_load 60 (.ldr .W64 .X64 false (.gpr 8) (.UnscaledOffset (.gpr 5) (-8))) using .X64, (.UnscaledOffset (.gpr 5) (-8)) => 61
  | 15, _, _ => by pair_scalar 61 (.addSubShift .W64 .SUBS .xzr (.gpr 8) (.gpr 2) .LSL 0) => 62
  | 16, _, _ => by pair_scalar 62 (.condSelect .W64 .CSEL (.gpr 2) (.gpr 8) (.gpr 2) .HI) => 63
  | 17, _, _ => by pair_scalar 63 (.addSubImm .W64 .SUB (.gpr 3) (.gpr 4) 8 false) => 64
  | 18, _, _ => by pair_scalar 64 (.addSubShift .W64 .SUB (.gpr 3) (.gpr 3) (.gpr 0) .LSL 0) => 65
  | 19, _, _ => by pair_scalar 65 (.bitfield .W64 .UBFM (.gpr 3) (.gpr 3) 4 63) => 66
  | 20, _, _ => by pair_scalar 66 (.addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 1 false) => 67
  | 21, _, _ => by pair_scalar 67 (.logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 5) .LSL 0) => 68
  | 22, _, _ => by pair_scalar 68 (.addSubImm .W64 .ADD (.gpr 7) (.gpr 4) 16 false) => 69
  | n + 23, outside, _ => False.elim (by omega)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem pair_check_part_4 (n : Nat) (inside : n < 23)
    (bound : n + 69 < words.length) : PairCheck (n + 69) bound :=
  match n, inside, bound with
  | 0, _, _ => by pair_scalar 69 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 6) .LSL 0) => 70
  | 1, _, _ => by pair_conditional 70 (.bCond .EQ 52) => 83 71
  | 2, _, _ => by pair_scalar 71 (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 5) .LSL 0) => 72
  | 3, _, _ => by pair_conditional 72 (.bCond .EQ 44) => 83 73
  | 4, _, _ => by pair_scalar 73 (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 5) .LSL 0) => 74
  | 5, _, _ => by pair_conditional 74 (.bCond .NE 8) => 76 75
  | 6, _, _ => by pair_scalar 75 (.addSubImm .W64 .SUB (.gpr 6) (.gpr 6) 16 false) => 76
  | 7, _, _ => by pair_load 76 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 0)) using .X64, (.Offset (.gpr 6) 0) => 77
  | 8, _, _ => by pair_store 77 (.str .X64 (.gpr 8) (.Offset (.gpr 7) 0)) using .X64, (.gpr 8), (.Offset (.gpr 7) 0) => 78
  | 9, _, _ => by pair_load 78 (.ldr .W64 .X64 false (.gpr 8) (.Offset (.gpr 6) 8)) using .X64, (.Offset (.gpr 6) 8) => 79
  | 10, _, _ => by pair_store 79 (.str .X64 (.gpr 8) (.Offset (.gpr 7) 8)) using .X64, (.gpr 8), (.Offset (.gpr 7) 8) => 80
  | 11, _, _ => by pair_scalar 80 (.addSubImm .W64 .ADD (.gpr 6) (.gpr 6) 16 false) => 81
  | 12, _, _ => by pair_scalar 81 (.addSubImm .W64 .ADD (.gpr 7) (.gpr 7) 16 false) => 82
  | 13, _, _ => by pair_branch 82 (-44) => 71
  | 14, _, _ => by pair_store 83 (.str .X64 (.gpr 1) (.Offset (.gpr 4) 0)) using .X64, (.gpr 1), (.Offset (.gpr 4) 0) => 84
  | 15, _, _ => by pair_store 84 (.str .X64 (.gpr 2) (.Offset (.gpr 4) 8)) using .X64, (.gpr 2), (.Offset (.gpr 4) 8) => 85
  | 16, _, _ => by pair_store 85 (.str .B8 (.gpr 3) (.Offset (.gpr 0) 0)) using .B8, (.gpr 3), (.Offset (.gpr 0) 0) => 86
  | 17, _, _ => by pair_scalar 86 (.moveWide .W64 .MOVZ (.gpr 0) 0 0) => 87
  | 18, _, _ => by pair_return 87 (.ret (.gpr 30))
  | 19, _, _ => by pair_scalar 88 (.moveWide .W64 .MOVZ (.gpr 0) 2 0) => 89
  | 20, _, _ => by pair_return 89 (.ret (.gpr 30))
  | 21, _, _ => by pair_scalar 90 (.moveWide .W64 .MOVZ (.gpr 0) 1 0) => 91
  | 22, _, _ => by pair_return 91 (.ret (.gpr 30))
  | n + 23, outside, _ => False.elim (by omega)

private theorem linked_pair_check (n : Nat) (bound : n < words.length) : PairCheck n bound := by
  have size : words.length = 92 := by decide +kernel
  by_cases first : n < 23
  · exact pair_check_part_1 n first bound
  by_cases second : n < 46
  · obtain ⟨k, equal⟩ : ∃ k, n = k+23 := ⟨n-23, by omega⟩
    subst n
    exact pair_check_part_2 k (by omega) bound
  by_cases third : n < 69
  · obtain ⟨k, equal⟩ : ∃ k, n = k+46 := ⟨n-46, by omega⟩
    subst n
    exact pair_check_part_3 k (by omega) bound
  · obtain ⟨k, equal⟩ : ∃ k, n = k+69 := ⟨n-69, by omega⟩
    subst n
    exact pair_check_part_4 k (by omega) bound

private theorem starts_running {base cont : Word} {s t : State} {trace : List Obs}
    (path : Chain (locatedTransition base cont) s trace t) (terminal : t.status = .Running) :
    s.status = .Running := by
  cases path with
  | nil => exact terminal
  | next step _ => exact step.1.2.1

private theorem pair_paths {base cont : Word} {s endS : State} {trS : List Obs}
    (pathS : Chain (locatedTransition base cont) s trS endS)
    (doneS : endS.pc = cont) (liveS : endS.status = .Running)
    (allowed : Word → Prop) (t endT : State) (trT : List Obs)
    (pathT : Chain (locatedTransition base cont) t trT endT)
    (doneT : endT.pc = cont) (liveT : endT.status = .Running)
    (same : sameOnReturn cont s t ∨ sameOnPath base s t)
    (linkS : reg s 30 = cont) (linkT : reg t 30 = cont)
    (agrees : AgreesAt s.mem t.mem allowed)
    (reads : ∀ o ∈ trS, ∀ e ∈ o.data, e.kind = .read →
      ∀ i < e.width, allowed (e.address + BitVec.ofNat 64 i)) : trS = trT := by
  induction pathS generalizing t trT with
  | nil =>
    cases pathT with
    | nil => rfl
    | next step _ =>
      have pcs : _ = _ := same.elim (fun h => h.1.trans h.2.symm) And.left
      exact (step.1.1 (pcs.symm.trans doneS)).elim
  | @next s mid endS o trace step tail ih =>
    obtain ⟨before, _, i, fetched, obs, eval⟩ := step.1
    obtain terminal | ⟨pcs, registers⟩ := same
    · exact (before terminal.1).elim
    cases pathT with
    | nil => exact (before (pcs.trans doneT)).elim
    | @next t midT endT other traceT stepT tailT =>
      obtain ⟨_, _, j, fetchedT, obsT, evalT⟩ := stepT.1
      obtain ⟨site, pc, code⟩ := step.2.2.2
      obtain ⟨siteT, pcT, codeT⟩ := stepT.2.2.2
      have siteEq := unique_site site.isLt siteT.isLt pc (pcs.trans pcT)
      have decodeSame : decode words[site.val] = decode words[siteT.val] := by
        simp only [siteEq]
      have instSame := Option.some.inj
        ((code.trans fetched).symm.trans (decodeSame.trans (codeT.trans fetchedT)))
      subst j
      have admittedReads : agreementReads allowed i s := by
        intro e included kind k small
        exact reads o (by simp) e (obs.symm ▸ included) kind k small
      have nextLive : ((program base).evalInst i s).status = .Running := by
        rw [← eval]
        exact starts_running tail liveS
      have nextLiveT : ((program base).evalInst i t).status = .Running := by
        rw [← evalT]
        exact starts_running tailT liveT
      obtain ⟨eventEq, nextLink, nextLinkT, nextAgree, nextSame⟩ :=
        linked_pair_check site.val site.isLt base cont s t allowed i (code.trans fetched)
          pc pcs linkS linkT (registers site.val site.isLt pc) agrees admittedReads nextLive nextLiveT
      rw [← eval] at nextLink
      rw [← evalT] at nextLinkT
      rw [← eval, ← evalT] at nextAgree nextSame
      have suffix := ih doneS liveS midT traceT tailT nextSame nextLink nextLinkT nextAgree
        (fun q found => reads q (List.mem_cons_of_mem _ found))
      rw [obs.trans (eventEq.trans obsT.symm), suffix]

/-- Paired ARM64 runs have identical fetched instructions and public memory observations. -/
theorem registered_paired (os : OS) :
    Paired (registered os) fun _ _ trace _ _ other _ => trace = other := by
  intro load other s t trace otherTrace last otherLast entered enteredT
    sameLayout key run runT done doneT
  obtain ⟨final, canonical, path, _, finish, abi, _, _⟩ := registered_execution os load s entered
  obtain ⟨otherFinal, otherCanonical, otherPath, _, otherFinish, otherAbi, _, _⟩ :=
    registered_execution os other t enteredT
  have equal := complete_unique
    (step := (registered os).step load s) (done := (registered os).complete load s)
    transition_deterministic (registered_terminal os load s) run done (located_runs path) finish
  have equalT := complete_unique
    (step := (registered os).step other t) (done := (registered os).complete other t)
    transition_deterministic (registered_terminal os other t) runT doneT
    (located_runs otherPath) otherFinish
  rw [equal.1, equalT.1]
  change layout load s = layout other t at sameLayout
  have code : load.actualEntry = other.actualEntry := congrArg Layout.code sameLayout
  have cont : (layout load s).continuation = (layout other t).continuation :=
    congrArg Layout.continuation sameLayout
  have equalPC : s.pc = t.pc := entered.1.pc.trans (code.trans enteredT.1.pc.symm)
  have list : reg s 0 = reg t 0 := congrArg Layout.list sameLayout
  have req : reg s 1 = reg t 1 := congrArg Layout.request sameLayout
  have linkT : reg t 30 = (layout load s).continuation := enteredT.1.continuation.trans cont.symm
  have linkS : reg s 30 = (layout load s).continuation := entered.1.continuation
  have initial : sameOnPath load.actualEntry s t := by
    refine ⟨equalPC, ?_⟩
    intro site bound pc
    have zero : atInstruction load.actualEntry 0 s := by simpa [atInstruction] using entered.1.pc
    have eq := unique_site bound (show 0 < words.length by decide +kernel) pc zero
    subst site
    simp [sameRegisters]
    exact ⟨list, req, linkS.trans linkT.symm⟩
  have agreement := public_entry_bytes s.mem t.mem (layout load s) entered.2.list entered.2.request key
  have readPath := registered_public_reads os load s canonical final entered (located_runs path)
  change Chain (locatedTransition other.actualEntry (layout other t).continuation)
    t otherCanonical otherFinal at otherPath
  rw [← code, ← cont] at otherPath
  exact pair_paths path finish abi.2.2.1 _ t otherFinal otherCanonical otherPath
    (otherFinish.trans cont.symm) otherAbi.2.2.1 (.inr initial) linkS linkT agreement readPath

private theorem registered_equal (os : OS) : Equal (requirements (registered os)) :=
  baseline (registered os)
    (fun load s trace t entered runs done => (registered_completed os load s trace t entered runs done).2.1)
    (fun load s trace t entered runs done => (registered_completed os load s trace t entered runs done).2.2)
    (fun load s trace t entered runs done => (registered_completed os load s trace t entered runs done).1)
    (registered_terminates os) (registered_trace_safe os) (registered_paired os) (registered_no_effects os)

theorem linux_equal : LinuxExpected := registered_equal .linux
theorem windows_equal : WindowsExpected := registered_equal .windows
theorem macos_equal : MacosExpected := registered_equal .macos

end Quic.RangesAdd.ARM64

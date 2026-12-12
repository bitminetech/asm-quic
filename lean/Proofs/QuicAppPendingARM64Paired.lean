import Proofs.QuicAppPendingARM64Scope
import Proofs.QuicAppPendingARM64Baseline

namespace Quic.AppPending.ARM64

open Arm64
open Quic.Expected.AppPending.Baseline
open Quic.Expected.AppPending.ARM64 (OS Entry Executes registered key observed)
open Quic.Put24.Contract (Load)
open Quic.AppPending.Baseline (datum publicReads)

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private abbrev g (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)

/-- Register values needed by subsequent instructions at each linked site. -/
private def SameRegisters (i : Nat) (s t : State) : Prop :=
  (i ≤ 64 → g s 0 = g t 0) ∧
  (i ≤ 64 → g s 1 = g t 1) ∧
  (i ≤ 64 → g s 2 = g t 2) ∧
  ((i ≤ 66 ∨ i = 69) → g s 3 = g t 3) ∧
  ((22 ≤ i ∧ i ≤ 64) → g s 4 = g t 4) ∧
  (i ∈ [5, 8, 9, 12, 13, 16, 19, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 66] → g s 9 = g t 9) ∧
  (i ∈ [13, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 53, 54, 55, 56, 57, 58, 59] → g s 10 = g t 10) ∧
  (i ∈ [27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] → g s 11 = g t 11) ∧
  (i ∈ [37, 39, 40, 41, 42, 43, 44, 47, 48, 54, 57, 59, 60] → g s 12 = g t 12) ∧
  (i ∈ [40, 44, 48, 60] → g s 13 = g t 13) ∧
  (g s 30 = g t 30) ∧
  (i ∈ [6, 10, 14, 17, 23, 28, 31, 41, 42, 45, 49, 55, 61, 64] → s.pstate = t.pstate)

private theorem sameRegistersSetPC (i : Nat) (s t : State) (l r : Word) :
    SameRegisters i (s.setPC l) (t.setPC r) = SameRegisters i s t := by
  rfl

private def PairLocation (base stop : Word) (s t : State) : Prop :=
  (s.pc = stop ∧ t.pc = stop) ∨
    ∃ i, i < words.length ∧ s.pc = site base i ∧ t.pc = site base i ∧ SameRegisters i s t

private def PairCheck (i : Nat) (inside : i < words.length) : Prop :=
  ∀ (base stop : Word) s t inst,
    decode words[i] = some inst → s.pc = site base i → t.pc = site base i →
    SameRegisters i s t →
    (∀ loc, (observed inst s).read = some loc → datum s.mem.read8 loc = datum t.mem.read8 loc) →
    ((program base).evalInst inst s).status = .Running →
    ((program base).evalInst inst t).status = .Running →
    observed inst s = observed inst t ∧
      PairLocation base stop ((program base).evalInst inst s) ((program base).evalInst inst t) ∨
      (observed inst s = observed inst t ∧ inst = .ret .lr ∧
        s.readReg64 .lr = t.readReg64 .lr)

set_option hygiene false in
local macro "paired_at" n:num op:term : tactic => `(tactic| (
  intro base stop s t inst dec pcS pcT keep mem runningS runningT
  have known : decode (words.getD $n 0) = some $op := by decide +kernel
  change decode (words.getD $n 0) = some inst at dec
  rw [known] at dec
  obtain rfl := Option.some.inj dec
  clear dec known
  have pcs := pcS.trans pcT.symm
  simp (config := {decide := true}) only [SameRegisters, List.mem_cons, List.not_mem_nil, and_true,
    true_and, true_implies, false_implies, false_or, or_false, and_false, false_and] at keep))

set_option hygiene false in
local macro "paired_to" n:num : tactic => `(tactic| (
  refine .inr ⟨$n, by decide +kernel, ?_, ?_, ?_⟩
  · simp only [State.advancePC, State.setPC, State.writeReg, State.writeReg64,
      State.setPState, State.setMem]
    simp only [pcS, site, BitVec.add_assoc]
    apply congrArg (fun offset : Word => base + offset)
    bv_decide
  · simp only [State.advancePC, State.setPC, State.writeReg, State.writeReg64,
      State.setPState, State.setMem]
    simp only [pcT, site, BitVec.add_assoc]
    apply congrArg (fun offset : Word => base + offset)
    bv_decide
  · try rw [sameRegistersSetPC]
    simp (config := {decide := true}) only [SameRegisters, List.mem_cons, List.not_mem_nil,
      and_true, true_and, true_implies, false_implies, false_or, or_false, and_false, false_and]
    simp [State.advancePC, State.setPC, State.setPState, State.setMem, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      Reg.lr, reduceCtorEq, BitVec.reduceEq, if_false, if_true] at keep ⊢
    try simp [BitVec.add_zero] at readEq
    first | exact keep | grind only))

set_option hygiene false in
local macro "paired_compute" : tactic => `(tactic| (
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
    execLogicalShift, execLogicalImm, execDataProc3, execMoveWide, evalAddSub, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg,
    Bool.false_eq_true, Bool.true_eq, if_true, if_false, BitVec.shiftLeft_zero, BitVec.zero_or]))

set_option hygiene false in
local macro "paired_simple" n:num op:term "=>" next:num : tactic => `(tactic| (
  paired_at $n $op
  refine .inl ⟨by simp [observed, pcs], ?_⟩
  paired_compute
  paired_to $next))

set_option hygiene false in
local macro "paired_branch" n:num op:term "=>" taken:num fall:num : tactic => `(tactic| (
  paired_at $n $op
  refine .inl ⟨by simp [observed, pcs], ?_⟩
  have flag : s.pstate = t.pstate := by grind only
  simp only [Program.evalInst, execInstWithSvc, flag]
  split
  · paired_to $taken
  · paired_to $fall))

set_option hygiene false in
local macro "paired_read_branch" n:num op:term "reg" rn:num "=>" taken:num fall:num : tactic => `(tactic| (
  paired_at $n $op
  refine .inl ⟨by simp [observed, pcs], ?_⟩
  have sameReg : g s $rn = g t $rn := by grind only
  have sameRead (size : Width) : s.readReg size (.gpr $rn) = t.readReg size (.gpr $rn) := by
    cases size
    · exact congrArg (fun w : Word => (w.setWidth 32).setWidth 64) sameReg
    · exact sameReg
  simp only [Program.evalInst, execInstWithSvc, Bool.false_eq_true, Bool.true_eq, if_true, if_false, Reg.x2]
  first | erw [sameRead] | erw [show s.readReg64 (.gpr $rn) = _ from sameReg]
  split <;> rename_i branch
  · try erw [if_pos branch]
    paired_to $taken
  · try erw [if_neg branch]
    paired_to $fall))

set_option hygiene false in
local macro "paired_memory" n:num op:term "reg" rn:num "imm" offset:num "width" sizeName:term "=>" next:num : tactic =>
  `(tactic| (
    paired_at $n $op
    have regEq : g s $rn = g t $rn := by grind only
    change s.readReg64 (.gpr $rn) = t.readReg64 (.gpr $rn) at regEq
    have eq : evalAddrMode s (.Offset (.gpr $rn) $offset) =
        evalAddrMode t (.Offset (.gpr $rn) $offset) := by simp only [evalAddrMode]; rw [regEq]
    have event : observed $op s = observed $op t := by
      simp only [observed]; rw [pcs, eq]
    have readEq : s.mem.readSized $sizeName false (s.readReg64 (.gpr $rn) + $offset) =
        t.mem.readSized $sizeName false (t.readReg64 (.gpr $rn) + $offset) := by
      rw [← regEq]
      have same := mem (s.readReg64 (.gpr $rn) + $offset, MemWidth.bytes $sizeName) rfl
      simpa [datum, Memory.readSized, MemWidth.bytes, read64_bytes] using same
    refine .inl ⟨event, ?_⟩
    simp only [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.not_true,
      Bool.false_eq_true, if_false] at runningS runningT ⊢
    split at runningS <;> rename_i permitS
    all_goals first | contradiction | skip
    split at runningT <;> rename_i permitT
    all_goals first | contradiction | skip
    simp only [permitS, permitT, Bool.false_eq_true, if_false]
    simp [State.readReg64, RegFile.read, BitVec.reduceEq] at readEq
    paired_to $next))

set_option hygiene false in
local macro "paired_store" n:num op:term "=>" next:num : tactic => `(tactic| (
    paired_at $n $op
    have regEq : s.readReg64 .x3 = t.readReg64 .x3 := keep.1
    have eq : evalAddrMode s (.Offset .x3 0) = evalAddrMode t (.Offset .x3 0) := by
      simp only [evalAddrMode]; rw [regEq]
    refine .inl ⟨by simp only [observed]; rw [pcs, eq], ?_⟩
    simp only [Program.evalInst, execInstWithSvc, execStr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Reg.x3,
      Bool.not_true, Bool.false_eq_true, if_false] at runningS runningT ⊢
    split at runningS <;> rename_i permitS
    all_goals first | contradiction | skip
    split at runningT <;> rename_i permitT
    all_goals first | contradiction | skip
    simp only [permitS, permitT, Bool.false_eq_true, if_false]
    paired_to $next))

private theorem linkedPair0 (bound : 0 < words.length) : PairCheck 0 bound := by
  paired_memory 0 (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) reg 1 imm 0 width .X64 => 1

private theorem linkedPair1 (bound : 1 < words.length) : PairCheck 1 bound := by
  paired_simple 1 (.addSubShift .W64 .ADD .x1 .x0 .x1 .LSL 0) => 2

private theorem linkedPair2 (bound : 2 < words.length) : PairCheck 2 bound := by
  paired_memory 2 (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0)) reg 2 imm 0 width .X64 => 3

private theorem linkedPair3 (bound : 3 < words.length) : PairCheck 3 bound := by
  paired_read_branch 3 (.cbz .W64 false .x2 32) reg 2 => 11 4

private theorem linkedPair4 (bound : 4 < words.length) : PairCheck 4 bound := by
  paired_memory 4 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) reg 1 imm 8 width .X64 => 5

private theorem linkedPair5 (bound : 5 < words.length) : PairCheck 5 bound := by
  paired_simple 5 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) => 6

private theorem linkedPair6 (bound : 6 < words.length) : PairCheck 6 bound := by
  paired_branch 6 (.bCond .NE 252) => 69 7

private theorem linkedPair7 (bound : 7 < words.length) : PairCheck 7 bound := by
  paired_memory 7 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 1336)) reg 1 imm 1336 width .X64 => 8

private theorem linkedPair8 (bound : 8 < words.length) : PairCheck 8 bound := by
  paired_simple 8 (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) 6) => 9

private theorem linkedPair9 (bound : 9 < words.length) : PairCheck 9 bound := by
  paired_simple 9 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) => 10

private theorem linkedPair10 (bound : 10 < words.length) : PairCheck 10 bound := by
  paired_branch 10 (.bCond .NE 236) => 69 11

private theorem linkedPair11 (bound : 11 < words.length) : PairCheck 11 bound := by
  paired_memory 11 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 72)) reg 1 imm 72 width .X64 => 12

private theorem linkedPair12 (bound : 12 < words.length) : PairCheck 12 bound := by
  paired_simple 12 (.moveWide .W64 .MOVZ (.gpr 10) 0x61c0 0) => 13

private theorem linkedPair13 (bound : 13 < words.length) : PairCheck 13 bound := by
  paired_simple 13 (.logicalShift .W64 .ANDS .xzr (.gpr 9) (.gpr 10) .LSL 0) => 14

private theorem linkedPair14 (bound : 14 < words.length) : PairCheck 14 bound := by
  paired_branch 14 (.bCond .NE 204) => 65 15

private theorem linkedPair15 (bound : 15 < words.length) : PairCheck 15 bound := by
  paired_memory 15 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 224)) reg 1 imm 224 width .X64 => 16

private theorem linkedPair16 (bound : 16 < words.length) : PairCheck 16 bound := by
  paired_simple 16 (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) => 17

private theorem linkedPair17 (bound : 17 < words.length) : PairCheck 17 bound := by
  paired_branch 17 (.bCond .NE 192) => 65 18

private theorem linkedPair18 (bound : 18 < words.length) : PairCheck 18 bound := by
  paired_memory 18 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 928)) reg 0 imm 928 width .X64 => 19

private theorem linkedPair19 (bound : 19 < words.length) : PairCheck 19 bound := by
  paired_simple 19 (.addSubShift .W64 .ADD .x0 .x0 (.gpr 9) .LSL 0) => 20

private theorem linkedPair20 (bound : 20 < words.length) : PairCheck 20 bound := by
  paired_memory 20 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 2184)) reg 1 imm 2184 width .X64 => 21

private theorem linkedPair21 (bound : 21 < words.length) : PairCheck 21 bound := by
  paired_simple 21 (.moveWide .W64 .MOVZ (.gpr 4) 352 0) => 22

private theorem linkedPair22 (bound : 22 < words.length) : PairCheck 22 bound := by
  paired_simple 22 (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) => 23

private theorem linkedPair23 (bound : 23 < words.length) : PairCheck 23 bound := by
  paired_branch 23 (.bCond .EQ 184) => 69 24

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem linkedPairPart0 (n : Nat) (small : n < 24)
    (bound : n < words.length) : PairCheck n bound :=
  match n, small, bound with
  | 0, _, bound => linkedPair0 bound
  | 1, _, bound => linkedPair1 bound
  | 2, _, bound => linkedPair2 bound
  | 3, _, bound => linkedPair3 bound
  | 4, _, bound => linkedPair4 bound
  | 5, _, bound => linkedPair5 bound
  | 6, _, bound => linkedPair6 bound
  | 7, _, bound => linkedPair7 bound
  | 8, _, bound => linkedPair8 bound
  | 9, _, bound => linkedPair9 bound
  | 10, _, bound => linkedPair10 bound
  | 11, _, bound => linkedPair11 bound
  | 12, _, bound => linkedPair12 bound
  | 13, _, bound => linkedPair13 bound
  | 14, _, bound => linkedPair14 bound
  | 15, _, bound => linkedPair15 bound
  | 16, _, bound => linkedPair16 bound
  | 17, _, bound => linkedPair17 bound
  | 18, _, bound => linkedPair18 bound
  | 19, _, bound => linkedPair19 bound
  | 20, _, bound => linkedPair20 bound
  | 21, _, bound => linkedPair21 bound
  | 22, _, bound => linkedPair22 bound
  | 23, _, bound => linkedPair23 bound
  | n + 24, outside, _ => False.elim (by omega)

private theorem linkedPair24 (bound : 24 < words.length) : PairCheck 24 bound := by
  paired_simple 24 (.dataProc3 .W64 .MADD (.gpr 10) (.gpr 9) (.gpr 4) .x0) => 25

private theorem linkedPair25 (bound : 25 < words.length) : PairCheck 25 bound := by
  paired_memory 25 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 24)) reg 10 imm 24 width .X64 => 26

private theorem linkedPair26 (bound : 26 < words.length) : PairCheck 26 bound := by
  paired_memory 26 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 10) 32)) reg 10 imm 32 width .X64 => 27

private theorem linkedPair27 (bound : 27 < words.length) : PairCheck 27 bound := by
  paired_simple 27 (.addSubImm .W64 .ADDS .xzr (.gpr 11) 1 false) => 28

private theorem linkedPair28 (bound : 28 < words.length) : PairCheck 28 bound := by
  paired_branch 28 (.bCond .EQ 0xffffffffffffffe8) => 22 29

private theorem linkedPair29 (bound : 29 < words.length) : PairCheck 29 bound := by
  paired_memory 29 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 10) 48)) reg 10 imm 48 width .X64 => 30

private theorem linkedPair30 (bound : 30 < words.length) : PairCheck 30 bound := by
  paired_simple 30 (.logicalImm .W64 .ANDS .xzr (.gpr 11) 0x600) => 31

private theorem linkedPair31 (bound : 31 < words.length) : PairCheck 31 bound := by
  paired_branch 31 (.bCond .NE 136) => 65 32

private theorem linkedPair32 (bound : 32 < words.length) : PairCheck 32 bound := by
  paired_read_branch 32 (.cbz .W64 false .x2 84) reg 2 => 53 33

private theorem linkedPair33 (bound : 33 < words.length) : PairCheck 33 bound := by
  paired_read_branch 33 (.tbz .W32 false (.gpr 11) 12 8) reg 11 => 35 34

private theorem linkedPair34 (bound : 34 < words.length) : PairCheck 34 bound := by
  paired_read_branch 34 (.tbz .W32 false (.gpr 11) 8 124) reg 11 => 65 35

private theorem linkedPair35 (bound : 35 < words.length) : PairCheck 35 bound := by
  paired_read_branch 35 (.tbz .W32 true (.gpr 11) 11 0xffffffffffffffcc) reg 11 => 22 36

private theorem linkedPair36 (bound : 36 < words.length) : PairCheck 36 bound := by
  paired_memory 36 (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 10) 128)) reg 10 imm 128 width .B8 => 37

private theorem linkedPair37 (bound : 37 < words.length) : PairCheck 37 bound := by
  paired_read_branch 37 (.cbz .W32 true (.gpr 12) 112) reg 12 => 65 38

private theorem linkedPair38 (bound : 38 < words.length) : PairCheck 38 bound := by
  paired_memory 38 (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 10) 104)) reg 10 imm 104 width .X64 => 39

private theorem linkedPair39 (bound : 39 < words.length) : PairCheck 39 bound := by
  paired_memory 39 (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 96)) reg 10 imm 96 width .X64 => 40

private theorem linkedPair40 (bound : 40 < words.length) : PairCheck 40 bound := by
  paired_simple 40 (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) => 41

private theorem linkedPair41 (bound : 41 < words.length) : PairCheck 41 bound := by
  paired_branch 41 (.bCond .EQ 40) => 51 42

private theorem linkedPair42 (bound : 42 < words.length) : PairCheck 42 bound := by
  paired_branch 42 (.bCond .HI 0xffffffffffffffb0) => 22 43

private theorem linkedPair43 (bound : 43 < words.length) : PairCheck 43 bound := by
  paired_memory 43 (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 120)) reg 10 imm 120 width .X64 => 44

private theorem linkedPair44 (bound : 44 < words.length) : PairCheck 44 bound := by
  paired_simple 44 (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) => 45

private theorem linkedPair45 (bound : 45 < words.length) : PairCheck 45 bound := by
  paired_branch 45 (.bCond .CS 0xffffffffffffffa4) => 22 46

private theorem linkedPair46 (bound : 46 < words.length) : PairCheck 46 bound := by
  paired_memory 46 (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 1) 2120)) reg 1 imm 2120 width .X64 => 47

private theorem linkedPair47 (bound : 47 < words.length) : PairCheck 47 bound := by
  paired_memory 47 (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 1) 2112)) reg 1 imm 2112 width .X64 => 48

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem linkedPairPart1 (n : Nat) (small : n < 24)
    (bound : (n + 24) < words.length) : PairCheck (n + 24) bound :=
  match n, small, bound with
  | 0, _, bound => linkedPair24 bound
  | 1, _, bound => linkedPair25 bound
  | 2, _, bound => linkedPair26 bound
  | 3, _, bound => linkedPair27 bound
  | 4, _, bound => linkedPair28 bound
  | 5, _, bound => linkedPair29 bound
  | 6, _, bound => linkedPair30 bound
  | 7, _, bound => linkedPair31 bound
  | 8, _, bound => linkedPair32 bound
  | 9, _, bound => linkedPair33 bound
  | 10, _, bound => linkedPair34 bound
  | 11, _, bound => linkedPair35 bound
  | 12, _, bound => linkedPair36 bound
  | 13, _, bound => linkedPair37 bound
  | 14, _, bound => linkedPair38 bound
  | 15, _, bound => linkedPair39 bound
  | 16, _, bound => linkedPair40 bound
  | 17, _, bound => linkedPair41 bound
  | 18, _, bound => linkedPair42 bound
  | 19, _, bound => linkedPair43 bound
  | 20, _, bound => linkedPair44 bound
  | 21, _, bound => linkedPair45 bound
  | 22, _, bound => linkedPair46 bound
  | 23, _, bound => linkedPair47 bound
  | n + 24, outside, _ => False.elim (by omega)

private theorem linkedPair48 (bound : 48 < words.length) : PairCheck 48 bound := by
  paired_simple 48 (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) => 49

private theorem linkedPair49 (bound : 49 < words.length) : PairCheck 49 bound := by
  paired_branch 49 (.bCond .CC 64) => 65 50

private theorem linkedPair50 (bound : 50 < words.length) : PairCheck 50 bound := by
  paired_simple 50 (.b 0xffffffffffffff90) => 22

private theorem linkedPair51 (bound : 51 < words.length) : PairCheck 51 bound := by
  paired_read_branch 51 (.tbz .W32 true (.gpr 11) 7 56) reg 11 => 65 52

private theorem linkedPair52 (bound : 52 < words.length) : PairCheck 52 bound := by
  paired_simple 52 (.b (40)) => 62

private theorem linkedPair53 (bound : 53 < words.length) : PairCheck 53 bound := by
  paired_simple 53 (.moveWide .W64 .MOVZ (.gpr 12) 0x1080 0) => 54

private theorem linkedPair54 (bound : 54 < words.length) : PairCheck 54 bound := by
  paired_simple 54 (.logicalShift .W64 .ANDS .xzr (.gpr 11) (.gpr 12) .LSL 0) => 55

private theorem linkedPair55 (bound : 55 < words.length) : PairCheck 55 bound := by
  paired_branch 55 (.bCond .NE 40) => 65 56

private theorem linkedPair56 (bound : 56 < words.length) : PairCheck 56 bound := by
  paired_memory 56 (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 10) 128)) reg 10 imm 128 width .B8 => 57

private theorem linkedPair57 (bound : 57 < words.length) : PairCheck 57 bound := by
  paired_read_branch 57 (.cbz .W32 true (.gpr 12) 32) reg 12 => 65 58

private theorem linkedPair58 (bound : 58 < words.length) : PairCheck 58 bound := by
  paired_memory 58 (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 10) 104)) reg 10 imm 104 width .X64 => 59

private theorem linkedPair59 (bound : 59 < words.length) : PairCheck 59 bound := by
  paired_memory 59 (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 96)) reg 10 imm 96 width .X64 => 60

private theorem linkedPair60 (bound : 60 < words.length) : PairCheck 60 bound := by
  paired_simple 60 (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) => 61

private theorem linkedPair61 (bound : 61 < words.length) : PairCheck 61 bound := by
  paired_branch 61 (.bCond .CC 16) => 65 62

private theorem linkedPair62 (bound : 62 < words.length) : PairCheck 62 bound := by
  paired_simple 62 (.logicalImm .W64 .AND (.gpr 11) (.gpr 11) 0x30) => 63

private theorem linkedPair63 (bound : 63 < words.length) : PairCheck 63 bound := by
  paired_simple 63 (.addSubImm .W64 .SUBS .xzr (.gpr 11) 16 false) => 64

private theorem linkedPair64 (bound : 64 < words.length) : PairCheck 64 bound := by
  paired_branch 64 (.bCond .NE 0xffffffffffffff58) => 22 65

private theorem linkedPair65 (bound : 65 < words.length) : PairCheck 65 bound := by
  paired_simple 65 (.moveWide .W64 .MOVZ (.gpr 9) 1 0) => 66

private theorem linkedPair66 (bound : 66 < words.length) : PairCheck 66 bound := by
  paired_store 66 (.str .X64 (.gpr 9) (.Offset .x3 0)) => 67

private theorem linkedPair67 (bound : 67 < words.length) : PairCheck 67 bound := by
  paired_simple 67 (.moveWide .W64 .MOVZ .x0 0 0) => 68

private theorem linkedPair68 (bound : 68 < words.length) : PairCheck 68 bound := by
  paired_at 68 (.ret .lr)
  exact .inr ⟨by simp [observed, pcs], rfl, keep⟩

private theorem linkedPair69 (bound : 69 < words.length) : PairCheck 69 bound := by
  paired_store 69 (.str .X64 .xzr (.Offset .x3 0)) => 70

private theorem linkedPair70 (bound : 70 < words.length) : PairCheck 70 bound := by
  paired_simple 70 (.moveWide .W64 .MOVZ .x0 0 0) => 71

private theorem linkedPair71 (bound : 71 < words.length) : PairCheck 71 bound := by
  paired_at 71 (.ret .lr)
  exact .inr ⟨by simp [observed, pcs], rfl, keep⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem linkedPairPart2 (n : Nat) (small : n < 24)
    (bound : (n + 48) < words.length) : PairCheck (n + 48) bound :=
  match n, small, bound with
  | 0, _, bound => linkedPair48 bound
  | 1, _, bound => linkedPair49 bound
  | 2, _, bound => linkedPair50 bound
  | 3, _, bound => linkedPair51 bound
  | 4, _, bound => linkedPair52 bound
  | 5, _, bound => linkedPair53 bound
  | 6, _, bound => linkedPair54 bound
  | 7, _, bound => linkedPair55 bound
  | 8, _, bound => linkedPair56 bound
  | 9, _, bound => linkedPair57 bound
  | 10, _, bound => linkedPair58 bound
  | 11, _, bound => linkedPair59 bound
  | 12, _, bound => linkedPair60 bound
  | 13, _, bound => linkedPair61 bound
  | 14, _, bound => linkedPair62 bound
  | 15, _, bound => linkedPair63 bound
  | 16, _, bound => linkedPair64 bound
  | 17, _, bound => linkedPair65 bound
  | 18, _, bound => linkedPair66 bound
  | 19, _, bound => linkedPair67 bound
  | 20, _, bound => linkedPair68 bound
  | 21, _, bound => linkedPair69 bound
  | 22, _, bound => linkedPair70 bound
  | 23, _, bound => linkedPair71 bound
  | n + 24, outside, _ => False.elim (by omega)

theorem linkedPair (n : Nat) (bound : n < words.length) : PairCheck n bound := by
  have size := decode_image.1
  by_cases first : n < 24
  · exact linkedPairPart0 n first bound
  by_cases second : n < 48
  · obtain ⟨k, eq⟩ : ∃ k, n = k + 24 := ⟨n - 24, by omega⟩
    subst n
    exact linkedPairPart1 k (by omega) bound
  · obtain ⟨k, eq⟩ : ∃ k, n = k + 48 := ⟨n - 48, by omega⟩
    subst n
    exact linkedPairPart2 k (by omega) bound



private theorem readBeforeStore (i : Fin words.length) (inst : Instr)
    (dec : decode words[i.val] = some inst) (s : State) (loc : Word × Nat)
    (read : (observed inst s).read = some loc) : i.val ≤ 66 := by
  have all : ∀ j : Fin words.length, 66 < j.val →
      (match decode words[j.val] with | some (.ldr ..) => false | _ => true) = true := by
    decide +kernel
  by_cases early : i.val ≤ 66
  · exact early
  · have noLoad := all i (by omega)
    rw [dec] at noLoad
    cases inst <;> simp_all [observed]

private theorem scopeAtSite {p : Public} {m : Memory} {s : State} {i : Fin words.length}
    (scope : AtScope p m s) (pc : s.pc = site p.entry i.val) (inside : s.pc ≠ p.returnPC) :
    Registers p m i.val s := by
  rcases scope with ret | ⟨j, fit, atJ, keep⟩
  · exact (inside ret).elim
  have eq := uniqueSite fit i.isLt (atJ.symm.trans pc)
  subst j
  exact keep

private theorem pairPC {base stop : Word} {s t : State} (paired : PairLocation base stop s t) :
    s.pc = t.pc := by
  rcases paired with ⟨left, right⟩ | ⟨_, _, left, right, _⟩ <;> exact left.trans right.symm

private theorem pathLive {base stop : Word} {pcs : List Word} {s t : State}
    (path : Path base stop pcs s t) (last : t.status = .Running) : s.status = .Running := by
  cases path with
  | done => exact last
  | step _ _ _ _ live _ _ _ => exact live

private theorem pairedPaths {os : OS} {p : Public} {ml mr : Memory}
    {s t f g : State} {xs ys : List Word}
    (left : Path p.entry p.returnPC xs s f) (right : Path p.entry p.returnPC ys t g)
    (finishL : f.pc = p.returnPC) (finishR : g.pc = p.returnPC)
    (liveL : f.status = .Running) (liveR : g.status = .Running)
    (scopeL : AtScope p ml s) (scopeR : AtScope p mr t)
    (paired : PairLocation p.entry p.returnPC s t)
    (connectionL : p.connectionOffset = Quic.Expected.AppPending.read64 ml.read8 p.args.offset)
    (connectionR : p.connectionOffset = Quic.Expected.AppPending.read64 mr.read8 p.args.offset)
    (tableL : p.streamOffset = Quic.Expected.AppPending.read64 ml.read8 (p.args.state + 928))
    (tableR : p.streamOffset = Quic.Expected.AppPending.read64 mr.read8 (p.args.state + 928))
    (headL : p.head = Quic.Expected.AppPending.read64 ml.read8 (p.connectionAddress + 2184))
    (headR : p.head = Quic.Expected.AppPending.read64 mr.read8 (p.connectionAddress + 2184))
    (chainL : Quic.Expected.AppPending.Slots ml.read8 p.tableAddress p.head p.indices)
    (chainR : Quic.Expected.AppPending.Slots mr.read8 p.tableAddress p.head p.indices)
    (sameRead : ∀ loc ∈ readPlan os.profile p, datum ml.read8 loc = datum mr.read8 loc) :
    ∃ es, Executes p.entry p.returnPC es s f ∧ Executes p.entry p.returnPC es t g := by
  induction left generalizing ys t g with
  | done =>
    cases right with
    | done => exact ⟨[], .done _ finishL, .done _ finishR⟩
    | step _ _ inside _ _ _ _ _ => exact (inside ((pairPC paired).symm.trans finishL)).elim
  | @step s q f pcs inst i pc inside dec running fetched step tail ih =>
    cases right with
    | done => exact (inside ((pairPC paired).trans finishR)).elim
    | @step t r g ys inst' j pc' inside' dec' running' fetched' step' tail' =>
      have sites := pc.symm.trans ((pairPC paired).trans pc')
      have idx : i = j := Fin.ext (uniqueSite i.isLt j.isLt sites)
      subst j
      have instEq := Option.some.inj (dec.symm.trans dec')
      subst inst'
      have keepL := scopeAtSite scopeL pc inside
      have keepR := scopeAtSite scopeR pc' inside'
      have nextLiveL : ((program p.entry).evalInst inst s).status = .Running :=
        step.symm ▸ pathLive tail liveL
      have nextLiveR : ((program p.entry).evalInst inst t).status = .Running :=
        step'.symm ▸ pathLive tail' liveR
      obtain ⟨safeL, laterL⟩ := linkedScope i.val i.isLt os p ml s inst dec pc keepL
        connectionL tableL headL chainL nextLiveL
      obtain ⟨_, laterR⟩ := linkedScope i.val i.isLt os p mr t inst dec pc' keepR
        connectionR tableR headR chainR nextLiveR
      have data : ∀ loc, (observed inst s).read = some loc →
          datum s.mem.read8 loc = datum t.mem.read8 loc := by
        intro loc seen
        have early := readBeforeStore i inst dec s loc seen
        rw [keepL.2.2.1 (.inl early), keepR.2.2.1 (.inl early)]
        exact sameRead loc (safeL.1 loc seen)
      have keep : SameRegisters i.val s t := by
        rcases paired with ret | ⟨k, bound, atK, _, registers⟩
        · exact (inside ret.1).elim
        have eq := uniqueSite bound i.isLt (atK.symm.trans pc)
        subst k
        exact registers
      have matched := linkedPair i.val i.isLt p.entry p.returnPC s t inst dec pc pc' keep data
        nextLiveL nextLiveR
      have event := matched.elim And.left And.left
      have pairNext : PairLocation p.entry p.returnPC
          ((program p.entry).evalInst inst s) ((program p.entry).evalInst inst t) := by
        rcases matched with ⟨_, next⟩ | ⟨_, op, _⟩
        · exact next
        · subst inst
          exact .inl ⟨keepL.1, keepR.1⟩
      rw [step] at laterL pairNext
      rw [step'] at laterR pairNext
      obtain ⟨es, leftRun, rightRun⟩ := ih tail' finishL finishR liveL liveR laterL laterR pairNext
      refine ⟨observed inst s :: es, .step running inside fetched (step.symm ▸ leftRun), ?_⟩
      rw [event]
      exact .step running' inside' fetched' (step'.symm ▸ rightRun)

theorem registered_trace (os : OS) : TracePublic (registered os) := by
  intro l args slots s es f l' args' slots' t es' g e e' runL runR same
  have sameArgs := congrArg Public.args same
  have sameSlots := congrArg Public.indices same
  change args = args' at sameArgs
  change slots = slots' at sameSlots
  subst args' slots'
  change key os l args slots s = key os l' args slots t at same
  change Executes l.actualEntry (returnPC l) es s f at runL
  change Executes l'.actualEntry (returnPC l') es' t g at runR
  let p := key os l args slots s
  have sameEntry : l.actualEntry = l'.actualEntry := congrArg Public.entry same
  have sameReturn : returnPC l = returnPC l' := congrArg Public.returnPC same
  obtain ⟨xs, _, lastL, pathL, _, _, abiL, _⟩ := registered_execution e
  obtain ⟨ys, _, lastR, pathR, _, _, abiR, _⟩ := registered_execution e'
  have finalL : lastL.pc = p.returnPC := abiL.1
  have finalR : lastR.pc = p.returnPC := abiR.1.trans sameReturn.symm
  have scopeR := entryScope e'
  have ownR := e'.ownership.chain
  rw [← same] at scopeR ownR
  have connectionR := congrArg Public.connectionOffset same
  have tableR := congrArg Public.streamOffset same
  have headR := congrArg Public.head same
  change p.connectionOffset = Quic.Expected.AppPending.read64 t.mem.read8 args.offset at connectionR
  change p.streamOffset = Quic.Expected.AppPending.read64 t.mem.read8 (args.state + 928) at tableR
  change p.head = Quic.Expected.AppPending.read64 t.mem.read8
    ((key os l' args slots t).connectionAddress + 2184) at headR
  rw [← same] at headR
  have reading : ∀ loc ∈ readPlan os.profile p, datum s.mem.read8 loc = datum t.mem.read8 loc := by
    have stack : os.profile.stack ≠ 8 := by cases os <;> decide
    intro loc member
    simp only [readPlan, stack, if_false, List.append_nil] at member
    exact publicReads same loc member
  have atEntry : PairLocation p.entry p.returnPC s t := by
    refine .inr ⟨0, by decide +kernel, ?_, ?_, ?_⟩
    · simpa [site, p, key, publicInputs] using e.pc
    · simpa [site, p, key, publicInputs, sameEntry] using e'.pc
    · simp (config := {decide := true}) only [SameRegisters, List.mem_cons, List.not_mem_nil,
        and_true, true_and, true_implies, false_implies, false_or, or_false, and_false, false_and]
      exact ⟨e.arguments.1.trans e'.arguments.1.symm, e.arguments.2.1.trans e'.arguments.2.1.symm,
        e.arguments.2.2.1.trans e'.arguments.2.2.1.symm, e.arguments.2.2.2.trans e'.arguments.2.2.2.symm,
        e.link.trans (sameReturn.trans e'.link.symm)⟩
  rw [← sameEntry, ← sameReturn] at pathR runR
  obtain ⟨_, leftRun, rightRun⟩ := pairedPaths pathL pathR finalL finalR abiL.2.1 abiR.2.1
    (entryScope e) scopeR atEntry rfl connectionR rfl tableR rfl headR e.ownership.chain ownR reading
  exact (uniqueExecution runL leftRun).1.trans (uniqueExecution runR rightRun).1.symm

end Quic.AppPending.ARM64

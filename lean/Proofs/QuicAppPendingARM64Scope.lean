import Proofs.QuicAppPendingARM64Run
import Expected.QuicAppPendingARM64Baseline
import Proofs.QuicAppPendingBaseline

namespace Quic.AppPending.ARM64

open Arm64 Quic.Baseline
open Quic.Expected.AppPending.Baseline
open Quic.Expected.AppPending.ARM64 (OS Entry Executes registered key observed)
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private abbrev g (s : State) (r : BitVec 5) := s.readReg64 (.gpr r)

private def KnownIndex (p : Public) (i : Word) : Prop := i = -1 ∨ i ∈ p.indices

def Registers (p : Public) (mem : Memory) (i : Nat) (s : State) : Prop :=
  s.readReg64 .lr = p.returnPC ∧ g s 3 = p.args.output ∧
  (i ≤ 66 ∨ i = 69 → s.mem = mem) ∧
  (i ≤ 19 → g s 0 = p.args.state) ∧
  (20 ≤ i ∧ i ≤ 64 → g s 0 = p.tableAddress) ∧
  (i = 0 → g s 1 = p.args.offset) ∧
  (i = 1 → g s 1 = p.connectionOffset) ∧
  (2 ≤ i ∧ i ≤ 64 → g s 1 = p.connectionAddress) ∧
  (i ≤ 2 → g s 2 = p.args.selector) ∧
  (22 ≤ i ∧ i ≤ 64 → g s 4 = 352) ∧
  (i = 19 → g s 9 = p.streamOffset) ∧
  (21 ≤ i ∧ i ≤ 64 → KnownIndex p (g s 9)) ∧
  (i = 23 → s.pstate.z = (g s 9 == -1)) ∧
  (i = 24 → g s 9 ∈ p.indices) ∧
  (25 ≤ i ∧ i ≤ 64 → ∃ k ∈ p.indices, g s 10 = slotAddress p.tableAddress k)

private theorem registersSetPC (p : Public) (mem : Memory) (i : Nat) (s : State) (pc : Word) :
    Registers p mem i (s.setPC pc) = Registers p mem i s := by
  rfl

def AtScope (p : Public) (mem : Memory) (s : State) : Prop :=
  s.pc = p.returnPC ∨ ∃ i, i < words.length ∧ s.pc = site p.entry i ∧ Registers p mem i s

def DataSafe (os : OS) (p : Public) (event : Access) : Prop :=
  (∀ read, event.read = some read → read ∈ readPlan os.profile p) ∧
  (∀ write, event.write = some write → write = (p.args.output, 8))

def ScopeCheck (i : Nat) (bound : i < words.length) : Prop :=
  ∀ (os : OS) p mem s inst,
    decode words[i] = some inst → s.pc = site p.entry i →
    Registers p mem i s →
    p.connectionOffset = Quic.Expected.AppPending.read64 mem.read8 p.args.offset →
    p.streamOffset = Quic.Expected.AppPending.read64 mem.read8 (p.args.state + 928) →
    p.head = Quic.Expected.AppPending.read64 mem.read8 (p.connectionAddress + 2184) →
    Quic.Expected.AppPending.Slots mem.read8 p.tableAddress p.head p.indices →
    ((program p.entry).evalInst inst s).status = .Running →
    DataSafe os p (observed inst s) ∧ AtScope p mem ((program p.entry).evalInst inst s)

private theorem headKnown {m : Memory} {table k : Word} {indices : List Word}
    (chain : Quic.Expected.AppPending.Slots m.read8 table k indices) :
    k = -1 ∨ k ∈ indices := by
  cases chain with
  | «end» => exact .inl rfl
  | next => exact .inr (by simp)

private theorem nextKnown {m : Memory} {table head : Word} {indices : List Word}
    (chain : Quic.Expected.AppPending.Slots m.read8 table head indices) {k : Word}
    (member : k ∈ indices) :
    m.read64 (slotAddress table k + 24) = -1 ∨
      m.read64 (slotAddress table k + 24) ∈ indices := by
  induction chain with
  | «end» => simp at member
  | @next k' rest valid tail ih =>
    rcases List.mem_cons.mp member with same | fromRest
    · subst k'
      simpa only [read64_bytes] using (headKnown tail).imp id (List.mem_cons_of_mem k)
    · exact (ih fromRest).imp id (List.mem_cons_of_mem k')

private theorem connAccess (os : OS) (p : Public) (i : Nat)
    (ok : i ∈ [8, 72, 224, 1336, 2112, 2120, 2184]) :
    (address p.connectionAddress i, 8) ∈ readPlan os.profile p := by
  simp only [readPlan, List.mem_append, stateReadPlan, List.mem_cons]
  exact Or.inl (Or.inr (Or.inl (Or.inr (List.mem_map.mpr ⟨i, ok, rfl⟩))))

private theorem slotAccess (os : OS) (p : Public) {i : Word}
    (owned : i ∈ p.indices) (loc : Word × Nat)
    (ok : loc ∈ slotReadPlan (slotAddress p.tableAddress i)) :
    loc ∈ readPlan os.profile p := by
  simp only [readPlan, List.mem_append, stateReadPlan, List.mem_cons]
  exact Or.inl (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨i, owned, ok⟩)))

private theorem addWordResult (a b : Word) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

set_option hygiene false in
local macro "scope_at" n:num op:term : tactic => `(tactic| (
  intro os p mem s inst dec pc keep connection table head chain running
  have known : decode (words.getD $n 0) = some $op := by decide +kernel
  change decode (words.getD $n 0) = some inst at dec
  rw [known] at dec
  obtain rfl := Option.some.inj dec
  clear dec known
  simp (config := {decide := true}) only [Registers, and_true, true_and,
    true_implies, false_implies, false_or, or_false, and_false, false_and] at keep))

set_option hygiene false in
local macro "advance_scope" n:num : tactic => `(tactic| (
  refine .inr ⟨$n, by decide +kernel, ?_, ?_⟩
  · simp only [State.advancePC, State.setPC, State.writeReg, State.writeReg64,
      State.setPState, State.setMem]
    simp only [pc, site, BitVec.add_assoc]
    apply congrArg (fun offset : Word => p.entry + offset)
    decide +kernel
  · try rw [registersSetPC]
    simp (config := {decide := true}) only [Registers, and_true, true_and,
      true_implies, false_implies, false_or, or_false, and_false, false_and]
    simp only [State.advancePC, State.setPC, State.setPState, State.setMem, State.readReg,
      State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
      Reg.lr, reduceCtorEq, BitVec.reduceEq, if_false, if_true] at keep ⊢
    simp [Public.connectionAddress, Public.tableAddress, Memory.readSized, read64_bytes, BitVec.shiftLeft_zero] at keep ⊢
    try simp [Public.connectionAddress, Public.tableAddress, read64_bytes, State.readReg64, RegFile.read] at nextIndex
    try simp only [State.readReg64, RegFile.read] at current
    try simp only [State.readReg64, RegFile.read] at flag
    first
    | exact keep
    | exact ⟨keep.1, keep.2.1, keep.2.2.1, keep.2.2.2.1, keep.2.2.2.2.1,
        keep.2.2.2.2.2.1, keep.2.2.2.2.2.2, flag⟩
    | exact ⟨keep.1, keep.2.1, keep.2.2.1, keep.2.2.2.1, keep.2.2.2.2.1,
        keep.2.2.2.2.2.1, keep.2.2.2.2.2.2.1, current⟩
    | exact ⟨keep.1, keep.2.1, keep.2.2.1, keep.2.2.2.1, keep.2.2.2.2.1,
        keep.2.2.2.2.2.1, keep.2.2.2.2.2.2.1⟩
    | grind only [slotAddress]))

set_option hygiene false in
local macro "empty_scope" : tactic => `(tactic| (
  constructor <;> intro loc seen <;> contradiction))

set_option hygiene false in
local macro "scope_compute" : tactic => `(tactic| (
  simp only [Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
    execLogicalShift, execLogicalImm, execDataProc3, execMoveWide, evalAddSub, evalLogical,
    shiftVal, shift64, State.readReg, State.writeReg, addWordResult,
    Bool.false_eq_true, Bool.true_eq, if_true, if_false, BitVec.shiftLeft_zero,
    BitVec.zero_or]))

set_option hygiene false in
local macro "scope_simple" n:num op:term "=>" next:num : tactic => `(tactic| (
  scope_at $n $op
  refine ⟨by empty_scope, ?_⟩
  scope_compute
  advance_scope $next))

set_option hygiene false in
local macro "scope_branch" n:num op:term "=>" taken:num fall:num : tactic => `(tactic| (
  scope_at $n $op
  refine ⟨by empty_scope, ?_⟩
  simp only [Program.evalInst, execInstWithSvc, Bool.true_eq, Bool.false_eq_true, if_true, if_false]
  split
  · advance_scope $taken
  · advance_scope $fall))

set_option hygiene false in
local macro "scope_permission" : tactic => `(tactic| (
  simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, evalAddrMode,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, Bool.not_true,
    Bool.false_eq_true, if_false] at running ⊢
  split at running <;> rename_i permit
  all_goals first | contradiction | simp only [permit, Bool.false_eq_true, if_false]))

set_option hygiene false in
local macro "scope_plain_load" n:num op:term "=>" next:num "using" rule:tactic : tactic => `(tactic| (
  scope_at $n $op
  refine ⟨⟨?_, by intro v h; contradiction⟩, ?_⟩
  · intro loc observedRead
    simp only [observed, evalAddrMode, MemWidth.bytes, Option.some.injEq, BitVec.add_zero] at observedRead
    subst loc
    $rule
  · scope_permission
    first
    | have admitted : KnownIndex p p.head := headKnown chain
      have exactHead : g s 1 = p.connectionAddress := by grind only
      have old : s.mem = mem := by grind only
      have nextIndex : KnownIndex p (s.mem.read64 (g s 1 + 2184)) := by
        rw [exactHead, old, read64_bytes, ← head]
        exact admitted
      advance_scope $next
    | have found : ∃ k ∈ p.indices, g s 10 = slotAddress p.tableAddress k := by grind only
      obtain ⟨k, belongs, pointer⟩ := found
      have old : s.mem = mem := by grind only
      have nextIndex : KnownIndex p (s.mem.read64 (g s 10 + 24)) := by
        rw [old, pointer]
        exact nextKnown chain belongs
      advance_scope $next
    | advance_scope $next))

set_option hygiene false in
local macro "conn_read" off:num : tactic => `(tactic| (
  have eq : g s 1 = p.connectionAddress := by grind only
  change s.readReg64 (.gpr 1) = _ at eq
  rw [eq]
  exact connAccess os p $off (by decide)))

set_option hygiene false in
local macro "slot_read" off:num width:num : tactic => `(tactic| (
  have found : ∃ k ∈ p.indices, g s 10 = slotAddress p.tableAddress k := by grind only
  obtain ⟨k, inside, addr⟩ := found
  change s.readReg64 (.gpr 10) = _ at addr
  rw [addr]
  apply slotAccess os p inside
  simp [slotReadPlan, address]))

private theorem linkedScope0 (bound : 0 < words.length) : ScopeCheck 0 bound := by scope_plain_load 0 (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)) => 1 using (
    have eq : s.readReg64 (.gpr 1) = p.args.offset := by grind only
    rw [eq]
    change (_ + BitVec.ofNat 64 _, _) ∈ readPlan os.profile p
    simp [readPlan, stateReadPlan])

private theorem linkedScope1 (bound : 1 < words.length) : ScopeCheck 1 bound := by scope_simple 1 (.addSubShift .W64 .ADD .x1 .x0 .x1 .LSL 0) => 2

private theorem linkedScope2 (bound : 2 < words.length) : ScopeCheck 2 bound := by scope_plain_load 2 (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 2) 0)) => 3 using (
    have eq : s.readReg64 (.gpr 2) = p.args.selector := by grind only
    rw [eq]
    change (_ + BitVec.ofNat 64 _, _) ∈ readPlan os.profile p
    simp [readPlan, stateReadPlan])

private theorem linkedScope3 (bound : 3 < words.length) : ScopeCheck 3 bound := by scope_branch 3 (.cbz .W64 false .x2 32) => 11 4

private theorem linkedScope4 (bound : 4 < words.length) : ScopeCheck 4 bound := by scope_plain_load 4 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 8)) => 5 using
    conn_read 8

private theorem linkedScope5 (bound : 5 < words.length) : ScopeCheck 5 bound := by scope_simple 5 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) => 6

private theorem linkedScope6 (bound : 6 < words.length) : ScopeCheck 6 bound := by scope_branch 6 (.bCond .NE 252) => 69 7

private theorem linkedScope7 (bound : 7 < words.length) : ScopeCheck 7 bound := by scope_plain_load 7 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 1336)) => 8 using
    conn_read 1336

private theorem linkedScope8 (bound : 8 < words.length) : ScopeCheck 8 bound := by scope_simple 8 (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) 6) => 9

private theorem linkedScope9 (bound : 9 < words.length) : ScopeCheck 9 bound := by scope_simple 9 (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false) => 10

private theorem linkedScope10 (bound : 10 < words.length) : ScopeCheck 10 bound := by scope_branch 10 (.bCond .NE 236) => 69 11

private theorem linkedScope11 (bound : 11 < words.length) : ScopeCheck 11 bound := by scope_plain_load 11 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 72)) => 12 using
    conn_read 72

private theorem linkedScope12 (bound : 12 < words.length) : ScopeCheck 12 bound := by scope_simple 12 (.moveWide .W64 .MOVZ (.gpr 10) 0x61c0 0) => 13

private theorem linkedScope13 (bound : 13 < words.length) : ScopeCheck 13 bound := by scope_simple 13 (.logicalShift .W64 .ANDS .xzr (.gpr 9) (.gpr 10) .LSL 0) => 14

private theorem linkedScope14 (bound : 14 < words.length) : ScopeCheck 14 bound := by scope_branch 14 (.bCond .NE 204) => 65 15

private theorem linkedScope15 (bound : 15 < words.length) : ScopeCheck 15 bound := by scope_plain_load 15 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 224)) => 16 using
    conn_read 224

private theorem linkedScope16 (bound : 16 < words.length) : ScopeCheck 16 bound := by scope_simple 16 (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false) => 17

private theorem linkedScope17 (bound : 17 < words.length) : ScopeCheck 17 bound := by scope_branch 17 (.bCond .NE 192) => 65 18

private theorem linkedScope18 (bound : 18 < words.length) : ScopeCheck 18 bound := by scope_plain_load 18 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 928)) => 19 using (
    have eq : s.readReg64 (.gpr 0) = p.args.state := by grind only
    rw [eq]
    change (_ + BitVec.ofNat 64 _, _) ∈ readPlan os.profile p
    simp [readPlan, stateReadPlan])

private theorem linkedScope19 (bound : 19 < words.length) : ScopeCheck 19 bound := by scope_simple 19 (.addSubShift .W64 .ADD .x0 .x0 (.gpr 9) .LSL 0) => 20

private theorem linkedScope20 (bound : 20 < words.length) : ScopeCheck 20 bound := by scope_plain_load 20 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 2184)) => 21 using
    conn_read 2184

private theorem linkedScope21 (bound : 21 < words.length) : ScopeCheck 21 bound := by scope_simple 21 (.moveWide .W64 .MOVZ (.gpr 4) 352 0) => 22

private theorem linkedScope22 (bound : 22 < words.length) : ScopeCheck 22 bound := by
  scope_at 22 (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false)
  refine ⟨by empty_scope, ?_⟩
  rw [cmpSentinel]
  have flag := sentinelZero (g s 9)
  advance_scope 23

private theorem linkedScope23 (bound : 23 < words.length) : ScopeCheck 23 bound := by
  scope_at 23 (.bCond .EQ 184)
  refine ⟨by empty_scope, ?_⟩
  simp only [Program.evalInst, execInstWithSvc, ConditionHolds]
  split
  · advance_scope 69
  · rename_i denied
    have index : KnownIndex p (g s 9) := keep.2.2.2.2.2.2.1
    have flag : s.pstate.z = (g s 9 == -1) := keep.2.2.2.2.2.2.2
    have current : g s 9 ∈ p.indices := by
      rcases index with terminal | allowed
      · have self : ((-1 : Word) == -1) = true := by decide
        rw [terminal, self] at flag
        exact (denied flag).elim
      · exact allowed
    advance_scope 24

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem linkedScopePart0 (n : Nat) (small : n < 24)
    (bound : n < words.length) : ScopeCheck n bound :=
  match n, small, bound with
  | 0, _, bound => linkedScope0 bound
  | 1, _, bound => linkedScope1 bound
  | 2, _, bound => linkedScope2 bound
  | 3, _, bound => linkedScope3 bound
  | 4, _, bound => linkedScope4 bound
  | 5, _, bound => linkedScope5 bound
  | 6, _, bound => linkedScope6 bound
  | 7, _, bound => linkedScope7 bound
  | 8, _, bound => linkedScope8 bound
  | 9, _, bound => linkedScope9 bound
  | 10, _, bound => linkedScope10 bound
  | 11, _, bound => linkedScope11 bound
  | 12, _, bound => linkedScope12 bound
  | 13, _, bound => linkedScope13 bound
  | 14, _, bound => linkedScope14 bound
  | 15, _, bound => linkedScope15 bound
  | 16, _, bound => linkedScope16 bound
  | 17, _, bound => linkedScope17 bound
  | 18, _, bound => linkedScope18 bound
  | 19, _, bound => linkedScope19 bound
  | 20, _, bound => linkedScope20 bound
  | 21, _, bound => linkedScope21 bound
  | 22, _, bound => linkedScope22 bound
  | 23, _, bound => linkedScope23 bound
  | n + 24, outside, _ => False.elim (by omega)

private theorem linkedScope24 (bound : 24 < words.length) : ScopeCheck 24 bound := by scope_simple 24 (.dataProc3 .W64 .MADD (.gpr 10) (.gpr 9) (.gpr 4) .x0) => 25

private theorem linkedScope25 (bound : 25 < words.length) : ScopeCheck 25 bound := by scope_plain_load 25 (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 24)) => 26 using
    slot_read 24 8

private theorem linkedScope26 (bound : 26 < words.length) : ScopeCheck 26 bound := by scope_plain_load 26 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 10) 32)) => 27 using
    slot_read 32 8

private theorem linkedScope27 (bound : 27 < words.length) : ScopeCheck 27 bound := by scope_simple 27 (.addSubImm .W64 .ADDS .xzr (.gpr 11) 1 false) => 28

private theorem linkedScope28 (bound : 28 < words.length) : ScopeCheck 28 bound := by scope_branch 28 (.bCond .EQ 0xffffffffffffffe8) => 22 29

private theorem linkedScope29 (bound : 29 < words.length) : ScopeCheck 29 bound := by scope_plain_load 29 (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 10) 48)) => 30 using
    slot_read 48 8

private theorem linkedScope30 (bound : 30 < words.length) : ScopeCheck 30 bound := by scope_simple 30 (.logicalImm .W64 .ANDS .xzr (.gpr 11) 0x600) => 31

private theorem linkedScope31 (bound : 31 < words.length) : ScopeCheck 31 bound := by scope_branch 31 (.bCond .NE 136) => 65 32

private theorem linkedScope32 (bound : 32 < words.length) : ScopeCheck 32 bound := by scope_branch 32 (.cbz .W64 false .x2 84) => 53 33

private theorem linkedScope33 (bound : 33 < words.length) : ScopeCheck 33 bound := by scope_branch 33 (.tbz .W32 false (.gpr 11) 12 8) => 35 34

private theorem linkedScope34 (bound : 34 < words.length) : ScopeCheck 34 bound := by scope_branch 34 (.tbz .W32 false (.gpr 11) 8 124) => 65 35

private theorem linkedScope35 (bound : 35 < words.length) : ScopeCheck 35 bound := by scope_branch 35 (.tbz .W32 true (.gpr 11) 11 0xffffffffffffffcc) => 22 36

private theorem linkedScope36 (bound : 36 < words.length) : ScopeCheck 36 bound := by scope_plain_load 36 (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 10) 128)) => 37 using
    slot_read 128 1

private theorem linkedScope37 (bound : 37 < words.length) : ScopeCheck 37 bound := by scope_branch 37 (.cbz .W32 true (.gpr 12) 112) => 65 38

private theorem linkedScope38 (bound : 38 < words.length) : ScopeCheck 38 bound := by scope_plain_load 38 (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 10) 104)) => 39 using
    slot_read 104 8

private theorem linkedScope39 (bound : 39 < words.length) : ScopeCheck 39 bound := by scope_plain_load 39 (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 96)) => 40 using
    slot_read 96 8

private theorem linkedScope40 (bound : 40 < words.length) : ScopeCheck 40 bound := by scope_simple 40 (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) => 41

private theorem linkedScope41 (bound : 41 < words.length) : ScopeCheck 41 bound := by scope_branch 41 (.bCond .EQ 40) => 51 42

private theorem linkedScope42 (bound : 42 < words.length) : ScopeCheck 42 bound := by scope_branch 42 (.bCond .HI 0xffffffffffffffb0) => 22 43

private theorem linkedScope43 (bound : 43 < words.length) : ScopeCheck 43 bound := by scope_plain_load 43 (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 120)) => 44 using
    slot_read 120 8

private theorem linkedScope44 (bound : 44 < words.length) : ScopeCheck 44 bound := by scope_simple 44 (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) => 45

private theorem linkedScope45 (bound : 45 < words.length) : ScopeCheck 45 bound := by scope_branch 45 (.bCond .CS 0xffffffffffffffa4) => 22 46

private theorem linkedScope46 (bound : 46 < words.length) : ScopeCheck 46 bound := by scope_plain_load 46 (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 1) 2120)) => 47 using
    conn_read 2120

private theorem linkedScope47 (bound : 47 < words.length) : ScopeCheck 47 bound := by scope_plain_load 47 (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 1) 2112)) => 48 using
    conn_read 2112

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem linkedScopePart1 (n : Nat) (small : n < 24)
    (bound : (n + 24) < words.length) : ScopeCheck (n + 24) bound :=
  match n, small, bound with
  | 0, _, bound => linkedScope24 bound
  | 1, _, bound => linkedScope25 bound
  | 2, _, bound => linkedScope26 bound
  | 3, _, bound => linkedScope27 bound
  | 4, _, bound => linkedScope28 bound
  | 5, _, bound => linkedScope29 bound
  | 6, _, bound => linkedScope30 bound
  | 7, _, bound => linkedScope31 bound
  | 8, _, bound => linkedScope32 bound
  | 9, _, bound => linkedScope33 bound
  | 10, _, bound => linkedScope34 bound
  | 11, _, bound => linkedScope35 bound
  | 12, _, bound => linkedScope36 bound
  | 13, _, bound => linkedScope37 bound
  | 14, _, bound => linkedScope38 bound
  | 15, _, bound => linkedScope39 bound
  | 16, _, bound => linkedScope40 bound
  | 17, _, bound => linkedScope41 bound
  | 18, _, bound => linkedScope42 bound
  | 19, _, bound => linkedScope43 bound
  | 20, _, bound => linkedScope44 bound
  | 21, _, bound => linkedScope45 bound
  | 22, _, bound => linkedScope46 bound
  | 23, _, bound => linkedScope47 bound
  | n + 24, outside, _ => False.elim (by omega)

private theorem linkedScope48 (bound : 48 < words.length) : ScopeCheck 48 bound := by scope_simple 48 (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) => 49

private theorem linkedScope49 (bound : 49 < words.length) : ScopeCheck 49 bound := by scope_branch 49 (.bCond .CC 64) => 65 50

private theorem linkedScope50 (bound : 50 < words.length) : ScopeCheck 50 bound := by scope_simple 50 (.b 0xffffffffffffff90) => 22

private theorem linkedScope51 (bound : 51 < words.length) : ScopeCheck 51 bound := by scope_branch 51 (.tbz .W32 true (.gpr 11) 7 56) => 65 52

private theorem linkedScope52 (bound : 52 < words.length) : ScopeCheck 52 bound := by scope_simple 52 (.b (40)) => 62

private theorem linkedScope53 (bound : 53 < words.length) : ScopeCheck 53 bound := by scope_simple 53 (.moveWide .W64 .MOVZ (.gpr 12) 0x1080 0) => 54

private theorem linkedScope54 (bound : 54 < words.length) : ScopeCheck 54 bound := by scope_simple 54 (.logicalShift .W64 .ANDS .xzr (.gpr 11) (.gpr 12) .LSL 0) => 55

private theorem linkedScope55 (bound : 55 < words.length) : ScopeCheck 55 bound := by scope_branch 55 (.bCond .NE 40) => 65 56

private theorem linkedScope56 (bound : 56 < words.length) : ScopeCheck 56 bound := by scope_plain_load 56 (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 10) 128)) => 57 using
    slot_read 128 1

private theorem linkedScope57 (bound : 57 < words.length) : ScopeCheck 57 bound := by scope_branch 57 (.cbz .W32 true (.gpr 12) 32) => 65 58

private theorem linkedScope58 (bound : 58 < words.length) : ScopeCheck 58 bound := by scope_plain_load 58 (.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 10) 104)) => 59 using
    slot_read 104 8

private theorem linkedScope59 (bound : 59 < words.length) : ScopeCheck 59 bound := by scope_plain_load 59 (.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 10) 96)) => 60 using
    slot_read 96 8

private theorem linkedScope60 (bound : 60 < words.length) : ScopeCheck 60 bound := by scope_simple 60 (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0) => 61

private theorem linkedScope61 (bound : 61 < words.length) : ScopeCheck 61 bound := by scope_branch 61 (.bCond .CC 16) => 65 62

private theorem linkedScope62 (bound : 62 < words.length) : ScopeCheck 62 bound := by scope_simple 62 (.logicalImm .W64 .AND (.gpr 11) (.gpr 11) 0x30) => 63

private theorem linkedScope63 (bound : 63 < words.length) : ScopeCheck 63 bound := by scope_simple 63 (.addSubImm .W64 .SUBS .xzr (.gpr 11) 16 false) => 64

private theorem linkedScope64 (bound : 64 < words.length) : ScopeCheck 64 bound := by scope_branch 64 (.bCond .NE 0xffffffffffffff58) => 22 65

private theorem linkedScope65 (bound : 65 < words.length) : ScopeCheck 65 bound := by scope_simple 65 (.moveWide .W64 .MOVZ (.gpr 9) 1 0) => 66

private theorem linkedScope66 (bound : 66 < words.length) : ScopeCheck 66 bound := by
  scope_at 66 (.str .X64 (.gpr 9) (.Offset .x3 0))
  refine ⟨⟨by intro r h; contradiction, ?_⟩, ?_⟩
  · intro v h
    simp only [observed, evalAddrMode, MemWidth.bytes, BitVec.add_zero, Option.some.injEq] at h
    subst v
    have ptr : g s 3 = p.args.output := by grind only
    change (g s 3 + (0 : Word), 8) = _
    rw [show ∀ a : Word, a + (0 : Word) = a from BitVec.add_zero]
    exact congrArg (fun a => (a, 8)) ptr
  · scope_permission
    advance_scope 67

private theorem linkedScope67 (bound : 67 < words.length) : ScopeCheck 67 bound := by scope_simple 67 (.moveWide .W64 .MOVZ .x0 0 0) => 68

private theorem linkedScope68 (bound : 68 < words.length) : ScopeCheck 68 bound := by
  scope_at 68 (.ret .lr)
  exact ⟨by empty_scope, .inl keep.1⟩

private theorem linkedScope69 (bound : 69 < words.length) : ScopeCheck 69 bound := by
  scope_at 69 (.str .X64 .xzr (.Offset .x3 0))
  refine ⟨⟨by intro r h; contradiction, ?_⟩, ?_⟩
  · intro v h
    simp only [observed, evalAddrMode, MemWidth.bytes, BitVec.add_zero, Option.some.injEq] at h
    subst v
    have ptr : g s 3 = p.args.output := by grind only
    change (g s 3 + (0 : Word), 8) = _
    rw [show ∀ a : Word, a + (0 : Word) = a from BitVec.add_zero]
    exact congrArg (fun a => (a, 8)) ptr
  · scope_permission
    advance_scope 70

private theorem linkedScope70 (bound : 70 < words.length) : ScopeCheck 70 bound := by scope_simple 70 (.moveWide .W64 .MOVZ .x0 0 0) => 71

private theorem linkedScope71 (bound : 71 < words.length) : ScopeCheck 71 bound := by
  scope_at 71 (.ret .lr)
  exact ⟨by empty_scope, .inl keep.1⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem linkedScopePart2 (n : Nat) (small : n < 24)
    (bound : (n + 48) < words.length) : ScopeCheck (n + 48) bound :=
  match n, small, bound with
  | 0, _, bound => linkedScope48 bound
  | 1, _, bound => linkedScope49 bound
  | 2, _, bound => linkedScope50 bound
  | 3, _, bound => linkedScope51 bound
  | 4, _, bound => linkedScope52 bound
  | 5, _, bound => linkedScope53 bound
  | 6, _, bound => linkedScope54 bound
  | 7, _, bound => linkedScope55 bound
  | 8, _, bound => linkedScope56 bound
  | 9, _, bound => linkedScope57 bound
  | 10, _, bound => linkedScope58 bound
  | 11, _, bound => linkedScope59 bound
  | 12, _, bound => linkedScope60 bound
  | 13, _, bound => linkedScope61 bound
  | 14, _, bound => linkedScope62 bound
  | 15, _, bound => linkedScope63 bound
  | 16, _, bound => linkedScope64 bound
  | 17, _, bound => linkedScope65 bound
  | 18, _, bound => linkedScope66 bound
  | 19, _, bound => linkedScope67 bound
  | 20, _, bound => linkedScope68 bound
  | 21, _, bound => linkedScope69 bound
  | 22, _, bound => linkedScope70 bound
  | 23, _, bound => linkedScope71 bound
  | n + 24, outside, _ => False.elim (by omega)

theorem linkedScope (n : Nat) (bound : n < words.length) : ScopeCheck n bound := by
  have size := decode_image.1
  by_cases first : n < 24
  · exact linkedScopePart0 n first bound
  by_cases second : n < 48
  · obtain ⟨k, eq⟩ : ∃ k, n = k + 24 := ⟨n - 24, by omega⟩
    subst n
    exact linkedScopePart1 k (by omega) bound
  · obtain ⟨k, eq⟩ : ∃ k, n = k + 48 := ⟨n - 48, by omega⟩
    subst n
    exact linkedScopePart2 k (by omega) bound


theorem uniqueSite {base : Word} {i j : Nat} (hi : i < words.length)
    (hj : j < words.length) (same : site base i = site base j) : i = j := by
  have size := decode_image.1
  have offsets : BitVec.ofNat 64 (4*i) = BitVec.ofNat 64 (4*j) := by
    unfold site at same
    bv_omega
  have equal := congrArg BitVec.toNat offsets
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 4*i < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4*j < 2^64 by omega)] at equal
  omega

private theorem codeFits {os : OS} {p : Public} (geo : Geometry os.profile p) {i : Nat}
    (within : i < words.length) : Fits (codeRegion os.profile p) (site p.entry i) 4 := by
  have eq : imageExtent os.profile = 4 * words.length := by cases os <;> decide +kernel
  have size := decode_image.1
  have fit : 4*i < 2^64 := by omega
  have fitBase : p.entry.toNat + 4*i < 2^64 := by
    have valid := geo.codeValid
    change p.entry.toNat + imageExtent os.profile ≤ _ at valid
    omega
  simp only [Fits, codeRegion, site, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt fitBase, eq]
  omega

private theorem widthFour (inst : Instr) (s : State) : (observed inst s).fetchWidth = 4 := by
  cases inst <;> rfl

private theorem pcObserved (inst : Instr) (s : State) : (observed inst s).pc = s.pc := by
  cases inst <;> rfl

private theorem scopePath {os : OS} {p : Public} {mem : Memory} {s t : State} {pcs : List Word}
    (path : Path p.entry p.returnPC pcs s t) (ret : t.pc = p.returnPC) (live : t.status = .Running)
    (scope : AtScope p mem s) (geo : Geometry os.profile p)
    (connection : p.connectionOffset = Quic.Expected.AppPending.read64 mem.read8 p.args.offset)
    (table : p.streamOffset = Quic.Expected.AppPending.read64 mem.read8 (p.args.state + 928))
    (head : p.head = Quic.Expected.AppPending.read64 mem.read8 (p.connectionAddress + 2184))
    (chain : Quic.Expected.AppPending.Slots mem.read8 p.tableAddress p.head p.indices) :
    ∃ es, Executes p.entry p.returnPC es s t ∧ es.length = pcs.length ∧
      ∀ event ∈ es, Allowed os.profile p event := by
  induction path with
  | done => exact ⟨[], .done _ ret, rfl, by simp⟩
  | @step s q t pcs inst index pc inside dec running fetched effect tail ih =>
    rcases scope with stopped | ⟨i, fit, atI, known⟩
    · exact False.elim (inside stopped)
    have idx := uniqueSite fit index.isLt (atI.symm.trans pc)
    subst i
    have nextLive : ((program p.entry).evalInst inst s).status = .Running := by
      rw [effect]
      cases tail with
      | done => exact live
      | step _ _ _ _ running _ _ _ => exact running
    obtain ⟨data, next⟩ := linkedScope index.val index.isLt os p mem s inst dec pc known
      connection table head chain nextLive
    rw [effect] at next
    obtain ⟨es, trace, count, safe⟩ := ih ret live next
    refine ⟨_, .step running inside fetched (effect.symm ▸ trace), congrArg Nat.succ count, ?_⟩
    intro e seen
    rcases List.mem_cons.mp seen with rfl | later
    · refine ⟨?_, data⟩
      rw [widthFour, pcObserved, pc]
      exact codeFits geo index.isLt
    · exact safe e later

theorem entryScope {os : OS} {l : Load os.profile} {a : Arguments}
    {slots : List Word} {s : State} (entry : Entry os l a slots s) :
    AtScope (key os l a slots s) s.mem s := by
  let p := key os l a slots s
  refine .inr ⟨0, by decide +kernel, ?_, ?_⟩
  · simpa [site, p, key, publicInputs] using entry.pc
  · simp (config := {decide := true}) only [Registers, and_true, true_and,
      true_implies, false_implies, false_or, or_false, and_false, false_and]
    exact ⟨entry.link, entry.arguments.2.2.2, entry.arguments.1,
      entry.arguments.2.1, entry.arguments.2.2.1⟩

theorem registered_scope {os : OS} {l : Load os.profile} {a : Arguments}
    {slots : List Word} {s t : State} {pcs : List Word} (entry : Entry os l a slots s)
    (path : Path l.actualEntry (returnPC l) pcs s t) (ret : t.pc = returnPC l)
    (live : t.status = .Running) :
    ∃ es, Executes l.actualEntry (returnPC l) es s t ∧ es.length = pcs.length ∧
      ∀ event ∈ es, Allowed os.profile (key os l a slots s) event := by
  exact scopePath path ret live (entryScope entry) entry.geometry rfl rfl rfl entry.ownership.chain

end Quic.AppPending.ARM64

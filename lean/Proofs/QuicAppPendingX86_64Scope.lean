import Proofs.QuicAppPendingX86_64Fetch
import Proofs.QuicAppPendingX86_64Run
import Proofs.QuicAppPendingBaseline

namespace Quic.AppPending.X86_64

open X86 Quic.Baseline
open Quic.Expected.AppPending (slotAddress)
open Quic.Expected.AppPending.Baseline hiding address
open Quic.Expected.AppPending.X86_64 (OS Entry Executes registered key observe)
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private def KnownIndex (p : Public) (i : Val) := i = -1 ∨ i ∈ p.indices

def Registers (p : Public) (initial : Mem) (off : Nat) (s : Cpu) : Prop :=
  s.regs.rcx = p.args.output ∧ s.regs.rsp = p.stack ∧
  s.mem.readSize .q s.regs.rsp = p.returnPC ∧ s.ms = none ∧
  ((off ≤ 266 ∨ off = 276) → s.mem = initial) ∧
  (off ≤ 72 → s.regs.rdi = p.args.state) ∧
  (79 ≤ off ∧ off ≤ 260 → s.regs.rdi = p.tableAddress) ∧
  (off = 0 → s.regs.rsi = p.args.offset) ∧
  (off = 3 → s.regs.rsi = p.connectionOffset) ∧
  (6 ≤ off ∧ off ≤ 260 → s.regs.rsi = p.connectionAddress) ∧
  (off ≤ 6 → s.regs.rdx = p.args.selector) ∧
  (86 ≤ off ∧ off ≤ 260 → KnownIndex p s.regs.r8) ∧
  (off = 90 → s.flags.zf = (s.regs.r8 == -1)) ∧
  (off = 96 ∨ off = 103 → s.regs.r8 ∈ p.indices) ∧
  (off = 103 → s.regs.r9 = s.regs.r8 * 352) ∧
  (106 ≤ off ∧ off ≤ 260 → ∃ i ∈ p.indices, s.regs.r9 = slotAddress p.tableAddress i)

def AtScope (p : Public) (initial : Mem) (s : Cpu) : Prop :=
  s.rip = p.returnPC ∨ ∃ off ∈ sites, s.rip = address p.entry off ∧ Registers p initial off s

def DataSafe (os : OS) (p : Public) (event : Access) : Prop :=
  (∀ read, event.read = some read → read ∈ readPlan os.profile p) ∧
  (∀ write, event.write = some write → write = (p.args.output, 8))

private def ScopeCheck (off : Nat) : Prop :=
  ∀ (os : OS) (p : Public) (initial : Mem) (s : Cpu) (i : Instr),
    decode (image.drop off) = some i → s.rip = address p.entry off →
    Registers p initial off s →
    p.connectionOffset = Quic.Expected.AppPending.read64 initial.read p.args.offset →
    p.streamOffset = Quic.Expected.AppPending.read64 initial.read (p.args.state + 928) →
    p.head = Quic.Expected.AppPending.read64 initial.read (p.connectionAddress + 2184) →
    Quic.Expected.AppPending.Slots initial.read p.tableAddress p.head p.indices →
    (∀ j < 8, ∀ k < 8, p.stack + BitVec.ofNat 64 j ≠ p.args.output + BitVec.ofNat 64 k) →
    (∀ site ∈ sites, canonical (address p.entry site) = true) →
    (step i s).ms = none →
    DataSafe os p (observe i s) ∧ AtScope p initial (step i s)

private theorem headKnown {m : Mem} {table k : Val} {indices : List Val}
    (chain : Quic.Expected.AppPending.Slots m.read table k indices) :
    k = -1 ∨ k ∈ indices := by
  cases chain with
  | «end» => exact .inl rfl
  | next => exact .inr (by simp)

private theorem nextKnown {m : Mem} {table head : Val} {indices : List Val}
    (chain : Quic.Expected.AppPending.Slots m.read table head indices) {k : Val}
    (member : k ∈ indices) :
    m.readSize .q (slotAddress table k + 24) = -1 ∨
      m.readSize .q (slotAddress table k + 24) ∈ indices := by
  induction chain with
  | «end» => simp at member
  | @next k' rest valid tail ih =>
    rcases List.mem_cons.mp member with equal | fromRest
    · subst k'
      simpa only [read64_bytes] using (headKnown tail).imp id (List.mem_cons_of_mem k)
    · exact (ih fromRest).imp id (List.mem_cons_of_mem k')

private theorem connAccess (os : OS) (p : Public) (i : Nat)
    (ok : i ∈ [8, 72, 224, 1336, 2112, 2120, 2184]) :
    (address p.connectionAddress i, 8) ∈ readPlan os.profile p := by
  simp only [readPlan, List.mem_append, stateReadPlan, List.mem_cons]
  exact Or.inl (Or.inr (Or.inl (Or.inr (List.mem_map.mpr ⟨i, ok, rfl⟩))))

private theorem slotAccess (os : OS) (p : Public) {i : Val}
    (owned : i ∈ p.indices) (loc : Val × Nat)
    (field : loc ∈ slotReadPlan (slotAddress p.tableAddress i)) : loc ∈ readPlan os.profile p := by
  simp only [readPlan, List.mem_append, stateReadPlan, List.mem_cons]
  exact Or.inl (Or.inr (Or.inr (List.mem_flatMap.mpr ⟨i, owned, field⟩)))

private theorem stackRead (os : OS) (p : Public) : (p.stack, 8) ∈ readPlan os.profile p := by
  unfold readPlan
  cases os <;> simp [OS.profile, Quic.Put24.Contract.Profile.stack]

private theorem returnBytes (m : Mem) (p : Public) (v : Val)
    (apart : ∀ j < 8, ∀ k < 8, p.stack + BitVec.ofNat 64 j ≠ p.args.output + BitVec.ofNat 64 k) :
    (m.writeSize .q p.args.output v).readSize .q p.stack = m.readSize .q p.stack := by
  rw [read64_bytes, read64_bytes]
  unfold Quic.Expected.AppPending.read64
  have preserved (i : Nat) (hi : i < 8) :
      (m.writeSize .q p.args.output v).read (p.stack + BitVec.ofNat 64 i) =
        m.read (p.stack + BitVec.ofNat 64 i) :=
    write_outside _ _ _ _ _ (apart i hi)
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [preserved 0 (by decide), preserved 1 (by decide), preserved 2 (by decide), preserved 3 (by decide),
    preserved 4 (by decide), preserved 5 (by decide), preserved 6 (by decide), preserved 7 (by decide)]

private theorem ripAdvance (base : Val) (old length new : Nat) (delta : Val)
    (target : BitVec.ofNat 64 old + BitVec.ofNat 64 length + delta = BitVec.ofNat 64 new)
    (s : Cpu) (pc : s.rip = address base old) :
    s.rip + BitVec.ofNat 64 length + delta = address base new := by
  simp only [pc, address, BitVec.add_assoc, ← target]

private theorem setRipRegs (p : Public) (initial : Mem) (off : Nat) (s : Cpu) (rip : Val) :
    Registers p initial off (s.setRip rip) = Registers p initial off s := rfl

private theorem mask (a : Val) : a &&& 18446744073709551615#64 = a :=
  BitVec.and_allOnes

private theorem addZero (a : Val) : a + (0 : Val) = a := BitVec.add_zero a

set_option hygiene false in
local macro "scope_at" n:num op:term : tactic => `(tactic| (
  intro os p initial s i decoded pc keep connection table head chain apart code nextLive
  have known : decode (image.drop $n) = some $op := by decide +kernel
  have eq := Option.some.inj (decoded.symm.trans known)
  subst i
  clear decoded known
  simp (config := {decide := true}) only [Registers, and_true, true_and, true_implies,
    false_implies, false_or, or_false, and_false, false_and] at keep
  have live : s.ms = none := by first | exact keep.2.2.2.1 | exact keep.2.2.2))

set_option hygiene false in
local macro "scope_advance" n:num : tactic => `(tactic| (
  refine .inr ⟨$n, by decide, ?_, ?_⟩
  · simp (config := {failIfUnchanged := false}) only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.writeMem, Cpu.undefBit, Oracle.draw]
    simp only [pc, address, BitVec.add_assoc]
    apply congrArg (fun offset : Val => p.entry + offset)
    bv_decide
  · try rw [setRipRegs]
    simp (config := {decide := true}) only [Registers, and_true, true_and, true_implies,
      false_implies, false_or, or_false, and_false, false_and]
    simp (config := {failIfUnchanged := false}) only [Cpu.setRip, Cpu.setReg, Cpu.setFlags, Cpu.writeMem, Cpu.undefBit, Oracle.draw,
      Regs.set, Regs.get, Value.writeView, Value.trunc, Size.mask, BitVec.and_allOnes,
      reduceCtorEq, if_false, if_true] at keep ⊢
    simp (config := {failIfUnchanged := false}) [Public.connectionAddress, Public.tableAddress, read64_bytes, readWord,
      Flags.addResult, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask,
      BitVec.and_allOnes, BitVec.add_zero] at keep ⊢
    simp only [mask, addZero] at *
    simp (config := {failIfUnchanged := false}) only [Public.connectionAddress, Public.tableAddress] at *
    try simp only [Flags.subResult, Value.trunc, Size.mask, mask, zero]
    first | exact keep | grind only [slotAddress, BitVec.add_comm]))

set_option hygiene false in
local macro "scope_exec" : tactic => `(tactic| (
  simp (config := {failIfUnchanged := false}) only [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.setRipChecked,
    Ea.addr, Ea.offset, Cpu.setFlags, Flags.addResult, Flags.logic, Flags.fromResult,
    Value.trunc, Size.mask, BitVec.and_allOnes, mask, imulrEncodable, BitVec.zero_add, BitVec.add_zero, addZero,
    Bool.false_eq_true, if_false, if_true]))

set_option hygiene false in
local macro "scope_empty" : tactic => `(tactic| (constructor <;> intro loc h <;> contradiction))

set_option hygiene false in
local macro "scope_compute" n:num op:term "=>" next:num : tactic => `(tactic| (
  scope_at $n $op
  refine ⟨by scope_empty, ?_⟩
  scope_exec
  scope_advance $next))

set_option hygiene false in
local macro "scope_read" n:num op:term "=>" next:num "reading" plan:tactic : tactic => `(tactic| (
  scope_at $n $op
  refine ⟨⟨?_, by intro loc h; contradiction⟩, ?_⟩
  · intro loc h
    simp only [observe, Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true, if_false, Option.some.injEq, BitVec.zero_add, BitVec.add_zero, addZero] at h
    subst loc
    $plan
  · have knownHead : KnownIndex p p.head := headKnown chain
    have knownNext : ∀ k ∈ p.indices, KnownIndex p
      (Quic.Expected.AppPending.read64 initial.read (slotAddress p.tableAddress k + 24)) := by
      intro k owned
      simpa only [read64_bytes] using nextKnown chain owned
    scope_exec
    scope_advance $next))

set_option hygiene false in
local macro "scope_branch" n:num condition:term "withDelta" delta:term "lengthIs" len:num "=>" target:num fall:num : tactic => `(tactic| (
  scope_at $n (⟨.jcc $condition $delta, $len⟩)
  refine ⟨by scope_empty, ?_⟩
  have jump := ripAdvance p.entry $n $len $target $delta (by bv_decide) s pc
  rw [branch_effect s live $condition $delta $len (jump.symm ▸ code $target (by decide))]
  by_cases h : Cc.eval $condition s.flags = true
  · simp only [h, if_true]
    scope_advance $target
  · simp only [h, if_false]
    scope_advance $fall))

set_option hygiene false in
local macro "scope_jump" n:num delta:term "lengthIs" len:num "=>" target:num : tactic => `(tactic| (
  scope_at $n (⟨.jmp (.rel $delta), $len⟩)
  refine ⟨by scope_empty, ?_⟩
  have jump := ripAdvance p.entry $n $len $target $delta (by bv_decide) s pc
  have valid := jump.symm ▸ code $target (by decide)
  scope_exec
  simp only [valid, if_true]
  scope_advance $target))

set_option hygiene false in
local macro "scope_conn" offset:num : tactic => `(tactic| (
  have ptr : s.regs.rsi = p.connectionAddress := by grind only
  rw [ptr]
  exact connAccess os p $offset (by decide)))

set_option hygiene false in
local macro "scope_slot" offset:num width:num : tactic => `(tactic| (
  have slot : ∃ k ∈ p.indices, s.regs.r9 = slotAddress p.tableAddress k := by grind only
  obtain ⟨k, owned, ptr⟩ := slot
  rw [ptr]
  have field : (Quic.Expected.AppPending.Baseline.address (slotAddress p.tableAddress k) $offset, $width) ∈
      slotReadPlan (slotAddress p.tableAddress k) := by
    simp [slotReadPlan, Quic.Expected.AppPending.Baseline.address]
  exact slotAccess os p owned _ field))

private theorem scope0 : ScopeCheck 0 := by
  scope_read 0 (⟨.mov .q (.reg .rsi) (.mem { base := some .rsi }), 3⟩) => 3 reading (
    have ptr : s.regs.rsi = p.args.offset := by grind only
    rw [ptr]
    simp [readPlan, stateReadPlan, addZero])

private theorem scope3 : ScopeCheck 3 := by
  scope_compute 3 (⟨.bin .add .q (.reg .rsi) (.reg .rdi), 3⟩) => 6

private theorem scope6 : ScopeCheck 6 := by
  scope_read 6 (⟨.mov .q (.reg .rdx) (.mem { base := some .rdx }), 3⟩) => 9 reading (
    have ptr : s.regs.rdx = p.args.selector := by grind only
    rw [ptr]
    simp [readPlan, stateReadPlan, addZero])

private theorem scope9 : ScopeCheck 9 := by
  scope_compute 9 (⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩) => 12

private theorem scope12 : ScopeCheck 12 := by
  scope_branch 12 .e withDelta 30 lengthIs 2 => 44 14

private theorem scope14 : ScopeCheck 14 := by
  scope_read 14 (⟨.bin .cmp .q (.mem { base := some .rsi, disp := 8 }) (.imm 2), 5⟩) => 19 reading scope_conn 8

private theorem scope19 : ScopeCheck 19 := by
  scope_branch 19 .ne withDelta 251 lengthIs 6 => 276 25

private theorem scope25 : ScopeCheck 25 := by
  scope_read 25 (⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 1336 }), 7⟩) => 32 reading scope_conn 1336

private theorem scope32 : ScopeCheck 32 := by
  scope_compute 32 (⟨.bin .and .d (.reg .rax) (.imm 6), 3⟩) => 35

private theorem scope35 : ScopeCheck 35 := by
  scope_compute 35 (⟨.bin .cmp .d (.reg .rax) (.imm 2), 3⟩) => 38

private theorem scope38 : ScopeCheck 38 := by
  scope_branch 38 .ne withDelta 232 lengthIs 6 => 276 44

private theorem scope44 : ScopeCheck 44 := by
  scope_read 44 (⟨.bin .test .q (.mem { base := some .rsi, disp := 72 }) (.imm 25024), 8⟩) => 52 reading scope_conn 72

private theorem scope52 : ScopeCheck 52 := by
  scope_branch 52 .ne withDelta 208 lengthIs 6 => 266 58

private theorem scope58 : ScopeCheck 58 := by
  scope_read 58 (⟨.bin .cmp .q (.mem { base := some .rsi, disp := 224 }) (.imm (-1)), 8⟩) => 66 reading scope_conn 224

private theorem scope66 : ScopeCheck 66 := by
  scope_branch 66 .ne withDelta 194 lengthIs 6 => 266 72

private theorem scope72 : ScopeCheck 72 := by
  scope_read 72 (⟨.bin .add .q (.reg .rdi) (.mem { base := some .rdi, disp := 928 }), 7⟩) => 79 reading (
    have ptr : s.regs.rdi = p.args.state := by grind only
    rw [ptr]
    simp [readPlan, stateReadPlan, addZero])

private theorem scope79 : ScopeCheck 79 := by
  scope_read 79 (⟨.mov .q (.reg .r8) (.mem { base := some .rsi, disp := 2184 }), 7⟩) => 86 reading (
    scope_conn 2184)

private theorem scope86 : ScopeCheck 86 := by
  scope_at 86 (⟨.bin .cmp .q (.reg .r8) (.imm (-1)), 4⟩)
  refine ⟨by scope_empty, ?_⟩
  have zero (v : Val) : (v - 18446744073709551615#64 = 0#64) =
      (v = 18446744073709551615#64) := by
    apply propext
    constructor <;> intro h <;> bv_omega
  scope_exec
  scope_advance 90

private theorem scope90 : ScopeCheck 90 := by
  scope_at 90 (⟨.jcc .e 180, 6⟩)
  refine ⟨by scope_empty, ?_⟩
  have jump := ripAdvance p.entry 90 6 276 180 (by decide) s pc
  rw [branch_effect s live .e 180 6 (jump.symm ▸ code 276 (by decide))]
  by_cases taken : s.flags.zf = true
  · simp only [Cc.eval, taken, if_true]
    scope_advance 276
  · simp only [Cc.eval, taken, if_false]
    have known : KnownIndex p s.regs.r8 := by grind only
    have zf : s.flags.zf = (s.regs.r8 == -1) := by grind only
    have active : s.regs.r8 ∈ p.indices := by
      rcases known with sentinel | active
      · simp [zf, sentinel] at taken
      · exact active
    scope_advance 96

private theorem scope96 : ScopeCheck 96 := by
  scope_at 96 (⟨.imulr .q .r9 (.reg .r8) (some 352), 7⟩)
  refine ⟨by scope_empty, ?_⟩
  scope_exec
  simp only [show (Size.q != Size.b) = true by decide, Bool.not_true, if_false, scale_low]
  scope_advance 103

private theorem scope103 : ScopeCheck 103 := by
  scope_compute 103 (⟨.bin .add .q (.reg .r9) (.reg .rdi), 3⟩) => 106

private theorem scope106 : ScopeCheck 106 := by
  scope_read 106 (⟨.mov .q (.reg .r8) (.mem { base := some .r9, disp := 24 }), 4⟩) => 110 reading scope_slot 24 8

private theorem scope110 : ScopeCheck 110 := by
  scope_read 110 (⟨.bin .cmp .q (.mem { base := some .r9, disp := 32 }) (.imm (-1)), 5⟩) => 115 reading scope_slot 32 8

private theorem scope115 : ScopeCheck 115 := by
  scope_branch 115 .e withDelta (-31) lengthIs 2 => 86 117

private theorem scope117 : ScopeCheck 117 := by
  scope_read 117 (⟨.mov .q (.reg .r10) (.mem { base := some .r9, disp := 48 }), 4⟩) => 121 reading scope_slot 48 8

private theorem scope121 : ScopeCheck 121 := by
  scope_compute 121 (⟨.bin .test .d (.reg .r10) (.imm 1536), 7⟩) => 128

private theorem scope128 : ScopeCheck 128 := by
  scope_branch 128 .ne withDelta 132 lengthIs 6 => 266 134

private theorem scope134 : ScopeCheck 134 := by
  scope_compute 134 (⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩) => 137

private theorem scope137 : ScopeCheck 137 := by
  scope_branch 137 .e withDelta 84 lengthIs 2 => 223 139

private theorem scope139 : ScopeCheck 139 := by
  scope_compute 139 (⟨.bin .test .d (.reg .r10) (.imm 4096), 7⟩) => 146

private theorem scope146 : ScopeCheck 146 := by
  scope_branch 146 .e withDelta 9 lengthIs 2 => 157 148

private theorem scope148 : ScopeCheck 148 := by
  scope_compute 148 (⟨.bin .test .d (.reg .r10) (.imm 256), 7⟩) => 155

private theorem scope155 : ScopeCheck 155 := by
  scope_branch 155 .e withDelta 109 lengthIs 2 => 266 157

private theorem scope157 : ScopeCheck 157 := by
  scope_compute 157 (⟨.bin .test .d (.reg .r10) (.imm 2048), 7⟩) => 164

private theorem scope164 : ScopeCheck 164 := by
  scope_branch 164 .ne withDelta (-80) lengthIs 2 => 86 166

private theorem scope166 : ScopeCheck 166 := by
  scope_read 166 (⟨.bin .test .b (.mem { base := some .r9, disp := 128 }) (.imm (-1)), 8⟩) => 174 reading scope_slot 128 1

private theorem scope174 : ScopeCheck 174 := by
  scope_branch 174 .ne withDelta 90 lengthIs 2 => 266 176

private theorem scope176 : ScopeCheck 176 := by
  scope_read 176 (⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 104 }), 4⟩) => 180 reading scope_slot 104 8

private theorem scope180 : ScopeCheck 180 := by
  scope_read 180 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 96 }), 4⟩) => 184 reading scope_slot 96 8

private theorem scope184 : ScopeCheck 184 := by
  scope_branch 184 .e withDelta 26 lengthIs 2 => 212 186

private theorem scope186 : ScopeCheck 186 := by
  scope_branch 186 .a withDelta (-102) lengthIs 2 => 86 188

private theorem scope188 : ScopeCheck 188 := by
  scope_read 188 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 120 }), 4⟩) => 192 reading scope_slot 120 8

private theorem scope192 : ScopeCheck 192 := by
  scope_branch 192 .ae withDelta (-108) lengthIs 2 => 86 194

private theorem scope194 : ScopeCheck 194 := by
  scope_read 194 (⟨.mov .q (.reg .rax) (.mem { base := some .rsi, disp := 2120 }), 7⟩) => 201 reading scope_conn 2120

private theorem scope201 : ScopeCheck 201 := by
  scope_read 201 (⟨.bin .cmp .q (.reg .rax) (.mem { base := some .rsi, disp := 2112 }), 7⟩) => 208 reading scope_conn 2112

private theorem scope208 : ScopeCheck 208 := by
  scope_branch 208 .b withDelta 56 lengthIs 2 => 266 210

private theorem scope210 : ScopeCheck 210 := by
  scope_jump 210 (-126) lengthIs 2 => 86

private theorem scope212 : ScopeCheck 212 := by
  scope_compute 212 (⟨.bin .test .d (.reg .r10) (.imm 128), 7⟩) => 219

private theorem scope219 : ScopeCheck 219 := by
  scope_branch 219 .ne withDelta 45 lengthIs 2 => 266 221

private theorem scope221 : ScopeCheck 221 := by
  scope_jump 221 29 lengthIs 2 => 252

private theorem scope223 : ScopeCheck 223 := by
  scope_compute 223 (⟨.bin .test .d (.reg .r10) (.imm 4224), 7⟩) => 230

private theorem scope230 : ScopeCheck 230 := by
  scope_branch 230 .ne withDelta 34 lengthIs 2 => 266 232

private theorem scope232 : ScopeCheck 232 := by
  scope_read 232 (⟨.bin .test .b (.mem { base := some .r9, disp := 128 }) (.imm (-1)), 8⟩) => 240 reading scope_slot 128 1

private theorem scope240 : ScopeCheck 240 := by
  scope_branch 240 .ne withDelta 24 lengthIs 2 => 266 242

private theorem scope242 : ScopeCheck 242 := by
  scope_read 242 (⟨.mov .q (.reg .r11) (.mem { base := some .r9, disp := 104 }), 4⟩) => 246 reading scope_slot 104 8

private theorem scope246 : ScopeCheck 246 := by
  scope_read 246 (⟨.bin .cmp .q (.reg .r11) (.mem { base := some .r9, disp := 96 }), 4⟩) => 250 reading scope_slot 96 8

private theorem scope250 : ScopeCheck 250 := by
  scope_branch 250 .b withDelta 14 lengthIs 2 => 266 252

private theorem scope252 : ScopeCheck 252 := by
  scope_compute 252 (⟨.bin .and .d (.reg .r10) (.imm 48), 4⟩) => 256

private theorem scope256 : ScopeCheck 256 := by
  scope_compute 256 (⟨.bin .cmp .d (.reg .r10) (.imm 16), 4⟩) => 260

private theorem scope260 : ScopeCheck 260 := by
  scope_branch 260 .ne withDelta (-180) lengthIs 6 => 86 266

private theorem scope266 : ScopeCheck 266 := by
  scope_at 266 (⟨.mov .q (.mem { base := some .rcx }) (.imm 1), 7⟩)
  refine ⟨⟨by intro loc h; contradiction, ?_⟩, ?_⟩
  · intro loc h
    have locEq : (s.regs.rcx, 8) = loc := Option.some.inj (by simpa [observe, Ea.addr, Ea.offset, Regs.get] using h)
    rw [← locEq, keep.1]
  · rw [storeOutput s live 1]
    refine .inr ⟨273, by decide, ?_, ?_⟩
    · simp only [pc, address, BitVec.add_assoc]
      rfl
    · simp (config := {decide := true}) only [Registers, and_true, true_and, true_implies,
        false_implies, false_or, or_false, and_false, false_and]
      simp only [keep.1, keep.2.1, returnBytes _ _ _ apart, live, true_and, and_true]
      simpa only [keep.2.1] using keep.2.2.1

private theorem scope273 : ScopeCheck 273 := by
  scope_compute 273 (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) => 275

private theorem scope275 : ScopeCheck 275 := by
  scope_at 275 (⟨.ret, 1⟩)
  refine ⟨⟨?_, by intro loc h; contradiction⟩, ?_⟩
  · intro loc h
    have locEq : (s.regs.rsp, 8) = loc := Option.some.inj h
    rw [← locEq, keep.2.1]
    exact stackRead os p
  · have ret := keep.2.2.1
    refine .inl ?_
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Regs.get, ret] at nextLive ⊢
    split <;> simp_all [Cpu.halt, Cpu.setReg]

private theorem scope276 : ScopeCheck 276 := by
  scope_at 276 (⟨.mov .q (.mem { base := some .rcx }) (.imm 0), 7⟩)
  refine ⟨⟨by intro loc h; contradiction, ?_⟩, ?_⟩
  · intro loc h
    have locEq : (s.regs.rcx, 8) = loc := Option.some.inj (by simpa [observe, Ea.addr, Ea.offset, Regs.get] using h)
    rw [← locEq, keep.1]
  · rw [storeOutput s live 0]
    refine .inr ⟨283, by decide, ?_, ?_⟩
    · simp only [pc, address, BitVec.add_assoc]
      rfl
    · simp (config := {decide := true}) only [Registers, and_true, true_and, true_implies,
        false_implies, false_or, or_false, and_false, false_and]
      simp only [keep.1, keep.2.1, returnBytes _ _ _ apart, live, true_and, and_true]
      simpa only [keep.2.1] using keep.2.2.1

private theorem scope283 : ScopeCheck 283 := by
  scope_compute 283 (⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩) => 285

private theorem scope285 : ScopeCheck 285 := by
  scope_at 285 (⟨.ret, 1⟩)
  refine ⟨⟨?_, by intro loc h; contradiction⟩, ?_⟩
  · intro loc h
    have locEq : (s.regs.rsp, 8) = loc := Option.some.inj h
    rw [← locEq, keep.2.1]
    exact stackRead os p
  · have ret := keep.2.2.1
    refine .inl ?_
    simp [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Regs.get, ret] at nextLive ⊢
    split <;> simp_all [Cpu.halt, Cpu.setReg]

private theorem scopePart0 (n : Nat) (atSite : n ∈ [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106]) : ScopeCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scope0
  · exact scope3
  · exact scope6
  · exact scope9
  · exact scope12
  · exact scope14
  · exact scope19
  · exact scope25
  · exact scope32
  · exact scope35
  · exact scope38
  · exact scope44
  · exact scope52
  · exact scope58
  · exact scope66
  · exact scope72
  · exact scope79
  · exact scope86
  · exact scope90
  · exact scope96
  · exact scope103
  · exact scope106

private theorem scopePart1 (n : Nat) (atSite : n ∈ [110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194]) : ScopeCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scope110
  · exact scope115
  · exact scope117
  · exact scope121
  · exact scope128
  · exact scope134
  · exact scope137
  · exact scope139
  · exact scope146
  · exact scope148
  · exact scope155
  · exact scope157
  · exact scope164
  · exact scope166
  · exact scope174
  · exact scope176
  · exact scope180
  · exact scope184
  · exact scope186
  · exact scope188
  · exact scope192
  · exact scope194

private theorem scopePart2 (n : Nat) (atSite : n ∈ [201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276, 283, 285]) : ScopeCheck n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at atSite
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact scope201
  · exact scope208
  · exact scope210
  · exact scope212
  · exact scope219
  · exact scope221
  · exact scope223
  · exact scope230
  · exact scope232
  · exact scope240
  · exact scope242
  · exact scope246
  · exact scope250
  · exact scope252
  · exact scope256
  · exact scope260
  · exact scope266
  · exact scope273
  · exact scope275
  · exact scope276
  · exact scope283
  · exact scope285

theorem linkedScope {i : Nat} (inSites : i ∈ sites) : ScopeCheck i := by
  rw [show sites = [0, 3, 6, 9, 12, 14, 19, 25, 32, 35, 38, 44, 52, 58, 66, 72, 79, 86, 90, 96, 103, 106] ++ [110, 115, 117, 121, 128, 134, 137, 139, 146, 148, 155, 157, 164, 166, 174, 176, 180, 184, 186, 188, 192, 194] ++ [201, 208, 210, 212, 219, 221, 223, 230, 232, 240, 242, 246, 250, 252, 256, 260, 266, 273, 275, 276, 283, 285] by decide] at inSites
  simp only [List.mem_append] at inSites
  rcases inSites with (left | middle) | right
  · exact scopePart0 i left
  · exact scopePart1 i middle
  · exact scopePart2 i right

theorem siteBound {i : Nat} (h : i ∈ sites) : i < image.length :=
  of_decide_eq_true (List.all_eq_true.mp (by decide : sites.all (fun j => decide (j < image.length)) = true) i h)

theorem uniqueSite {base : Val} {i j : Nat} (hi : i < image.length)
    (hj : j < image.length) (same : address base i = address base j) : i = j := by
  have size : image.length < 2^64 := by decide
  have offsets : BitVec.ofNat 64 i = BitVec.ofNat 64 j := by
    unfold address at same
    bv_omega
  have equal := congrArg BitVec.toNat offsets
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi size),
    Nat.mod_eq_of_lt (Nat.lt_trans hj size)] using equal

private theorem decodeFits : (List.range image.length).all (fun i =>
    match decode (image.drop i) with
    | none => true
    | some inst => decide (i + inst.len ≤ image.length)) = true := by
  decide +kernel

private theorem codeFits {os : OS} {p : Public} (geo : Geometry os.profile p)
    {i : Nat} {inst : Instr} (within : i < image.length) (decoded : decode (image.drop i) = some inst) :
    Fits (codeRegion os.profile p) (address p.entry i) inst.len := by
  have h := List.all_eq_true.mp decodeFits i (List.mem_range.mpr within)
  rw [decoded] at h
  have fit : i + inst.len ≤ image.length := of_decide_eq_true h
  have w : i < 2^64 := Nat.lt_trans within (by decide)
  have valid := geo.codeValid
  change p.entry.toNat + imageExtent os.profile ≤ _ at valid
  rw [imageSize os] at valid
  have sum : p.entry.toNat + i < 2^64 := by omega
  simp only [Fits, codeRegion, address, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt w, Nat.mod_eq_of_lt sum, imageSize os]
  omega

private theorem fetchView (inst : Instr) (s : Cpu) :
    (observe inst s).pc = s.rip ∧ (observe inst s).fetchWidth = inst.len := by
  obtain ⟨op, len⟩ := inst
  cases op <;> (try exact ⟨rfl, rfl⟩)
  all_goals
    unfold observe
    split <;> exact ⟨rfl, rfl⟩

theorem scopePath {os : OS} {p : Public} {mem : Mem} {s t : Cpu} {count : Nat}
    (path : ExactSteps p.entry count s t) (ret : t.rip = p.returnPC) (live : t.ms = none)
    (scope : AtScope p mem s) (geo : Geometry os.profile p)
    (outside : ∀ off < image.length, address p.entry off ≠ p.returnPC)
    (connection : p.connectionOffset = Quic.Expected.AppPending.read64 mem.read p.args.offset)
    (table : p.streamOffset = Quic.Expected.AppPending.read64 mem.read (p.args.state + 928))
    (head : p.head = Quic.Expected.AppPending.read64 mem.read (p.connectionAddress + 2184))
    (chain : Quic.Expected.AppPending.Slots mem.read p.tableAddress p.head p.indices)
    (apart : ∀ j < 8, ∀ k < 8, p.stack + BitVec.ofNat 64 j ≠ p.args.output + BitVec.ofNat 64 k)
    (code : ∀ i ∈ sites, canonical (address p.entry i) = true) :
    ∃ es, Executes p.entry p.returnPC es s t ∧ es.length = count ∧
      ∀ event ∈ es, Allowed os.profile p event := by
  induction path with
  | done => exact ⟨[], .done _ ret, rfl, by simp⟩
  | @next s t n off i running loaded pc fit decoded _ tail ih =>
    obtain ⟨within, fetched⟩ := fetchExact loaded pc fit decoded
    have inside : s.rip ≠ p.returnPC := pc ▸ outside off within
    rcases scope with stopped | ⟨k, atK, pcK, known⟩
    · exact False.elim (inside stopped)
    have eq := uniqueSite (siteBound atK) within (pcK.symm.trans pc)
    subst k
    have nextLive : (step i s).ms = none := by
      cases tail with
      | done => exact live
      | next running _ _ _ _ _ _ => exact running
    obtain ⟨data, next⟩ := linkedScope atK os p mem s i decoded pc known
      connection table head chain apart code nextLive
    obtain ⟨es, trace, count, safe⟩ := ih ret live next
    refine ⟨_, .next running inside fetched trace, congrArg Nat.succ count, ?_⟩
    intro e seen
    rcases List.mem_cons.mp seen with rfl | later
    · refine ⟨?_, data⟩
      rw [(fetchView i s).1, (fetchView i s).2, pc]
      exact codeFits geo within decoded
    · exact safe e later

theorem entryScope {os : OS} {l : Load os.profile} {a : Arguments}
    {slots : List Val} {s : Cpu} (e : Entry os l a slots s) :
    AtScope (key os l a slots s) s.mem s := by
  let p := key os l a slots s
  refine .inr ⟨0, by decide +kernel, ?_, ?_⟩
  · simpa [address, p, key, publicInputs] using e.pc
  · simp (config := {decide := true}) only [Registers, and_true, true_and,
      true_implies, false_implies, false_or, or_false, and_false, false_and]
    exact ⟨e.arguments.2.2.2, rfl, e.returnWord, e.live,
      e.arguments.1, e.arguments.2.1, e.arguments.2.2.1⟩

open Quic.AppPending.Baseline (address_contains)

theorem entryOutside {os : OS} {l : Load os.profile} {a : Arguments}
    {slots : List Val} {s : Cpu} (e : Entry os l a slots s) :
    ∀ off < image.length, address l.actualEntry off ≠ returnPC l := by
  intro i within eq
  let p := key os l a slots s
  have hit := address_contains (codeRegion os.profile p) e.geometry.codeValid
    (by simpa [codeRegion, imageSize] using within :
      i < (codeRegion os.profile p).size)
  change (codeRegion os.profile p).Contains (address l.actualEntry i) at hit
  rw [eq] at hit
  apply e.geometry.returnOutside _ hit
  change (returnPC l).toNat ≤ (returnPC l).toNat ∧
    (returnPC l).toNat < (returnPC l).toNat + returnWidth os.profile
  cases os <;> simp [OS.profile, returnWidth]

theorem entryCanonical {os : OS} {l : Load os.profile} {a : Arguments}
    {slots : List Val} {s : Cpu} (e : Entry os l a slots s) :
    ∀ i ∈ sites, canonical (address l.actualEntry i) = true := by
  intro i h
  apply e.codeCanonical
  rw [imageSize]
  exact siteBound h

theorem entryStackApart {os : OS} {l : Load os.profile} {a : Arguments}
    {slots : List Val} {s : Cpu} (e : Entry os l a slots s) :
    ∀ i < 8, ∀ j < 8, s.regs.rsp + BitVec.ofNat 64 i ≠ a.output + BitVec.ofNat 64 j := by
  let p := key os l a slots s
  have apart : ∀ i < 8, ∀ j < 8,
      p.stack + BitVec.ofNat 64 i ≠ p.args.output + BitVec.ofNat 64 j := by
    intro i hi j hj eq
    have hs := address_contains (stackRegion os.profile p) e.geometry.stackValid
      (by simpa [stackRegion, stackSize] using hi : i < (stackRegion os.profile p).size)
    change (stackRegion os.profile p).Contains (p.stack + BitVec.ofNat 64 i) at hs
    rw [eq] at hs
    exact e.geometry.outputSeparate _ (by
      simp only [List.mem_cons]
      exact .inr (.inr (.inr (.inr (.inl rfl)))) ) _
      (address_contains _ e.geometry.outputValid hj) hs
  exact apart

theorem registered_scope {os : OS} {l : Load os.profile} {a : Arguments}
    {slots : List Val} {s t : Cpu} {count : Nat} (e : Entry os l a slots s)
    (path : ExactSteps l.actualEntry count s t) (ret : t.rip = returnPC l) (live : t.ms = none) :
    ∃ es, Executes l.actualEntry (returnPC l) es s t ∧ es.length = count ∧
      ∀ event ∈ es, Allowed os.profile (key os l a slots s) event := by
  exact scopePath path ret live (entryScope e) e.geometry (entryOutside e)
    rfl rfl rfl e.ownership.chain (entryStackApart e) (entryCanonical e)

end Quic.AppPending.X86_64

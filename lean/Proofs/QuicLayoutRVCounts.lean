import Proofs.QuicLayoutRVKey

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
attribute [local irreducible] readWord byteAt word
set_option linter.unusedSimpArgs false

def live19 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections)

def checkConnPositive (x : Config) : Check :=
  ⟨0 < x.connections, [.field 17 56, .silent 18]⟩

theorem checkConnPositive_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 62 70 (live17 entry.context) (live19 entry.context)
      (checkConnPositive (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.field 17 56, .silent 18] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2⟩ := regs
  let s17 := writeAt c s 66 .t0 (word (cfg c).connections)
  have at17 := writeAtSite start 66 .t0 (word (cfg c).connections)
  have step17 : BeforeReturn s [readEvent c 17 c.configPtr 56] s17 :=
    configLoad h room 17 start ra0 .t0 56 (by decide) (by decide) (by decide) rfl rfl rfl
  let s18 := branchAt c s17 70 290 (Test.equal.taken (word (cfg c).connections) 0)
  have at18 := branchAtSite at17 70 290 (Test.equal.taken (word (cfg c).connections) 0)
  have step18 : BeforeReturn s17 [plain c 18] s18 :=
    retireSilentBranch h (site 18) (siteListed 18) at17 rfl 290 (by decide) 224 (by decide)
      .t0 .zero .equal (word (cfg c).connections) 0 (by (try dsimp only [s17]); layout_reg) rfl rfl
  have small : (cfg c).connections < 2^64 := cfgBound c 56
  have correct : (0 < (cfg c).connections) ↔ (Test.equal.taken (word (cfg c).connections) 0) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (0 : Address) = 0 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at18 correct
  refine ⟨s18, step17.join (step18), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s18, s17, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [s18, s17] <;> layout_reg <;> first | assumption | rfl

def live21 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections)

def checkConnBound (x : Config) : Check :=
  ⟨x.connections < 2^16, [.silent 19, .silent 20]⟩

theorem checkConnBound_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (_room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 70 76 (live19 entry.context) (live21 entry.context)
      (checkConnBound (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.silent 19, .silent 20] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0⟩ := regs
  let s19 := writeAt c s 72 .a7 65536
  have at19 := writeAtSite start 72 .a7 65536
  have step19 : BeforeReturn s [plain c 19] s19 :=
    retireSilent h (site 19) (siteListed 19) start rfl rfl .a7 65536
      (regLui 16 .a7 rfl)
  let s20 := branchAt c s19 76 290 (Test.atLeast.taken (word (cfg c).connections) 65536)
  have at20 := branchAtSite at19 76 290 (Test.atLeast.taken (word (cfg c).connections) 65536)
  have step20 : BeforeReturn s19 [plain c 20] s20 :=
    retireSilentBranch h (site 20) (siteListed 20) at19 rfl 290 (by decide) 218 (by decide)
      .t0 .a7 .atLeast (word (cfg c).connections) 65536 (by (try dsimp only [s19]); layout_reg; exact rt0) (by (try dsimp only [s19]); layout_reg) rfl
  have small : (cfg c).connections < 2^64 := cfgBound c 56
  have correct : ((cfg c).connections < 2^16) ↔ (Test.atLeast.taken (word (cfg c).connections) 65536) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (65536 : Address) = 65536 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at20 correct
  refine ⟨s20, step19.join (step20), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s20, s19, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [s20, s19] <;> layout_reg <;> first | assumption | rfl

def live23 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams)

def checkStreamsPositive (x : Config) : Check :=
  ⟨0 < x.streams, [.field 21 64, .silent 22]⟩

theorem checkStreamsPositive_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 76 84 (live21 entry.context) (live23 entry.context)
      (checkStreamsPositive (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.field 21 64, .silent 22] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0⟩ := regs
  let s21 := writeAt c s 80 .t1 (word (cfg c).streams)
  have at21 := writeAtSite start 80 .t1 (word (cfg c).streams)
  have step21 : BeforeReturn s [readEvent c 21 c.configPtr 64] s21 :=
    configLoad h room 21 start ra0 .t1 64 (by decide) (by decide) (by decide) rfl rfl rfl
  let s22 := branchAt c s21 84 290 (Test.equal.taken (word (cfg c).streams) 0)
  have at22 := branchAtSite at21 84 290 (Test.equal.taken (word (cfg c).streams) 0)
  have step22 : BeforeReturn s21 [plain c 22] s22 :=
    retireSilentBranch h (site 22) (siteListed 22) at21 rfl 290 (by decide) 210 (by decide)
      .t1 .zero .equal (word (cfg c).streams) 0 (by (try dsimp only [s21]); layout_reg) rfl rfl
  have small : (cfg c).streams < 2^64 := cfgBound c 64
  have correct : (0 < (cfg c).streams) ↔ (Test.equal.taken (word (cfg c).streams) 0) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (0 : Address) = 0 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at22 correct
  refine ⟨s22, step21.join (step22), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s22, s21, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [s22, s21] <;> layout_reg <;> first | assumption | rfl

def live25 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams)

def checkStreamsBound (x : Config) : Check :=
  ⟨x.streams ≤ 2^20, [.silent 23, .silent 24]⟩

theorem checkStreamsBound_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (_room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 84 92 (live23 entry.context) (live25 entry.context)
      (checkStreamsBound (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.silent 23, .silent 24] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1⟩ := regs
  let s23 := writeAt c s 88 .a7 1048576
  have at23 := writeAtSite start 88 .a7 1048576
  have step23 : BeforeReturn s [plain c 23] s23 :=
    retireSilent h (site 23) (siteListed 23) start rfl rfl .a7 1048576
      (regLui 256 .a7 rfl)
  let s24 := branchAt c s23 92 290 (Test.below.taken 1048576 (word (cfg c).streams))
  have at24 := branchAtSite at23 92 290 (Test.below.taken 1048576 (word (cfg c).streams))
  have step24 : BeforeReturn s23 [plain c 24] s24 :=
    retireSilentBranch h (site 24) (siteListed 24) at23 rfl 290 (by decide) 202 (by decide)
      .a7 .t1 .below 1048576 (word (cfg c).streams) (by (try dsimp only [s23]); layout_reg) (by (try dsimp only [s23]); layout_reg; exact rt1) rfl
  have small : (cfg c).streams < 2^64 := cfgBound c 64
  have correct : ((cfg c).streams ≤ 2^20) ↔ (Test.below.taken 1048576 (word (cfg c).streams)) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1048576 : Address) = 1048576 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at24 correct
  refine ⟨s24, step23.join (step24), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s24, s23, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [s24, s23] <;> layout_reg <;> first | assumption | rfl

def live28 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkHeapMinimum (x : Config) : Check :=
  ⟨2^16 ≤ x.heapBytes, [.field 25 72, .silent 26, .silent 27]⟩

theorem checkHeapMinimum_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 92 102 (live25 entry.context) (live28 entry.context)
      (checkHeapMinimum (cfg entry.context)) 3 := by
  refine ⟨by change Checked [.field 25 72, .silent 26, .silent 27] 3; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1⟩ := regs
  let s25 := writeAt c s 96 .t2 (word (cfg c).heapBytes)
  have at25 := writeAtSite start 96 .t2 (word (cfg c).heapBytes)
  have step25 : BeforeReturn s [readEvent c 25 c.configPtr 72] s25 :=
    configLoad h room 25 start ra0 .t2 72 (by decide) (by decide) (by decide) rfl rfl rfl
  let s26 := writeAt c s25 98 .a7 65536
  have at26 := writeAtSite at25 98 .a7 65536
  have step26 : BeforeReturn s25 [plain c 26] s26 :=
    retireSilent h (site 26) (siteListed 26) at25 rfl rfl .a7 65536
      (regLui 16 .a7 rfl)
  let s27 := branchAt c s26 102 290 (Test.below.taken (word (cfg c).heapBytes) 65536)
  have at27 := branchAtSite at26 102 290 (Test.below.taken (word (cfg c).heapBytes) 65536)
  have step27 : BeforeReturn s26 [plain c 27] s27 :=
    retireSilentBranch h (site 27) (siteListed 27) at26 rfl 290 (by decide) 192 (by decide)
      .t2 .a7 .below (word (cfg c).heapBytes) 65536 (by (try dsimp only [s26, s25]); layout_reg) (by (try dsimp only [s26, s25]); layout_reg) rfl
  have small : (cfg c).heapBytes < 2^64 := cfgBound c 72
  have correct : (2^16 ≤ (cfg c).heapBytes) ↔ (Test.below.taken (word (cfg c).heapBytes) 65536) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (65536 : Address) = 65536 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at27 correct
  refine ⟨s27, step25.join (step26.join (step27)), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s27, s26, s25, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s27, s26, s25] <;> layout_reg <;> first | assumption | rfl

def live31 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkHeapMaximum (x : Config) : Check :=
  ⟨x.heapBytes ≤ 2^40, [.silent 28, .silent 29, .silent 30]⟩

theorem checkHeapMaximum_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (_room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 102 110 (live28 entry.context) (live31 entry.context)
      (checkHeapMaximum (cfg entry.context)) 3 := by
  refine ⟨by change Checked [.silent 28, .silent 29, .silent 30] 3; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2⟩ := regs
  let s28 := writeAt c s 104 .a7 1
  have at28 := writeAtSite start 104 .a7 1
  have step28 : BeforeReturn s [plain c 28] s28 :=
    retireSilent h (site 28) (siteListed 28) start rfl rfl .a7 1
      (regAddi 1 .zero .a7 0 rfl rfl)
  let s29 := writeAt c s28 106 .a7 1099511627776
  have at29 := writeAtSite at28 106 .a7 1099511627776
  have step29 : BeforeReturn s28 [plain c 29] s29 :=
    retireSilent h (site 29) (siteListed 29) at28 rfl rfl .a7 1099511627776
      (regShift 40 .a7 1 (by (try dsimp only [s28]); layout_reg) rfl)
  let s30 := branchAt c s29 110 290 (Test.below.taken 1099511627776 (word (cfg c).heapBytes))
  have at30 := branchAtSite at29 110 290 (Test.below.taken 1099511627776 (word (cfg c).heapBytes))
  have step30 : BeforeReturn s29 [plain c 30] s30 :=
    retireSilentBranch h (site 30) (siteListed 30) at29 rfl 290 (by decide) 184 (by decide)
      .a7 .t2 .below 1099511627776 (word (cfg c).heapBytes) (by (try dsimp only [s29, s28]); layout_reg) (by (try dsimp only [s29, s28]); layout_reg; exact rt2) rfl
  have small : (cfg c).heapBytes < 2^64 := cfgBound c 72
  have correct : ((cfg c).heapBytes ≤ 2^40) ↔ (Test.below.taken 1099511627776 (word (cfg c).heapBytes)) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1099511627776 : Address) = 1099511627776 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at30 correct
  refine ⟨s30, step28.join (step29.join (step30)), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s30, s29, s28, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s30, s29, s28] <;> layout_reg <;> first | assumption | rfl


end Quic.Layout.RISCV64

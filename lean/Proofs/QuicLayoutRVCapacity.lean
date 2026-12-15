import Proofs.QuicLayoutRVCredit

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
attribute [local irreducible] readWord byteAt word
set_option linter.unusedSimpArgs false

def live56 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkFlags (x : Config) : Check :=
  ⟨x.flags ≤ 1, [.field 53 136, .silent 54, .silent 55]⟩

theorem checkFlags_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 190 200 (live53 entry.context) (live56 entry.context)
      (checkFlags (cfg entry.context)) 3 := by
  refine ⟨by change Checked [.field 53 136, .silent 54, .silent 55] 3; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2⟩ := regs
  let s53 := writeAt c s 194 .a6 (word (cfg c).flags)
  have at53 := writeAtSite start 194 .a6 (word (cfg c).flags)
  have step53 : BeforeReturn s [readEvent c 53 c.configPtr 136] s53 :=
    configLoad h room 53 start ra0 .a6 136 (by decide) (by decide) (by decide) rfl rfl rfl
  let s54 := writeAt c s53 196 .a7 1
  have at54 := writeAtSite at53 196 .a7 1
  have step54 : BeforeReturn s53 [plain c 54] s54 :=
    retireSilent h (site 54) (siteListed 54) at53 rfl rfl .a7 1
      (regAddi 1 .zero .a7 0 rfl rfl)
  let s55 := branchAt c s54 200 290 (Test.below.taken 1 (word (cfg c).flags))
  have at55 := branchAtSite at54 200 290 (Test.below.taken 1 (word (cfg c).flags))
  have step55 : BeforeReturn s54 [plain c 55] s55 :=
    retireSilentBranch h (site 55) (siteListed 55) at54 rfl 290 (by decide) 94 (by decide)
      .a7 .a6 .below 1 (word (cfg c).flags) (by (try dsimp only [s54, s53]); layout_reg) (by (try dsimp only [s54, s53]); layout_reg) rfl
  have small : (cfg c).flags < 2^64 := cfgBound c 136
  have correct : ((cfg c).flags ≤ 1) ↔ (Test.below.taken 1 (word (cfg c).flags)) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1 : Address) = 1 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at55 correct
  refine ⟨s55, step53.join (step54.join (step55)), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s55, s54, s53, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s55, s54, s53] <;> layout_reg <;> first | assumption | rfl

def live59 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkUpdate (x : Config) : Check :=
  ⟨x.keyUpdate < 2^23, [.field 56 184, .silent 57, .silent 58]⟩

theorem checkUpdate_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 200 212 (live56 entry.context) (live59 entry.context)
      (checkUpdate (cfg entry.context)) 3 := by
  refine ⟨by change Checked [.field 56 184, .silent 57, .silent 58] 3; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2⟩ := regs
  let s56 := writeAt c s 204 .a6 (word (cfg c).keyUpdate)
  have at56 := writeAtSite start 204 .a6 (word (cfg c).keyUpdate)
  have step56 : BeforeReturn s [readEvent c 56 c.configPtr 184] s56 :=
    configLoad h room 56 start ra0 .a6 184 (by decide) (by decide) (by decide) rfl rfl rfl
  let s57 := writeAt c s56 208 .a7 8388608
  have at57 := writeAtSite at56 208 .a7 8388608
  have step57 : BeforeReturn s56 [plain c 57] s57 :=
    retireSilent h (site 57) (siteListed 57) at56 rfl rfl .a7 8388608
      (regLui 2048 .a7 rfl)
  let s58 := branchAt c s57 212 290 (Test.atLeast.taken (word (cfg c).keyUpdate) 8388608)
  have at58 := branchAtSite at57 212 290 (Test.atLeast.taken (word (cfg c).keyUpdate) 8388608)
  have step58 : BeforeReturn s57 [plain c 58] s58 :=
    retireSilentBranch h (site 58) (siteListed 58) at57 rfl 290 (by decide) 82 (by decide)
      .a6 .a7 .atLeast (word (cfg c).keyUpdate) 8388608 (by (try dsimp only [s57, s56]); layout_reg) (by (try dsimp only [s57, s56]); layout_reg) rfl
  have small : (cfg c).keyUpdate < 2^64 := cfgBound c 184
  have correct : ((cfg c).keyUpdate < 2^23) ↔ (Test.atLeast.taken (word (cfg c).keyUpdate) 8388608) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (8388608 : Address) = 8388608 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at58 correct
  refine ⟨s58, step56.join (step57.join (step58)), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s58, s57, s56, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s58, s57, s56] <;> layout_reg <;> first | assumption | rfl

def live62 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes) ∧
  Arg.a6.read s = some (word (cfg c).sent)

def checkSentMin (x : Config) : Check :=
  ⟨16 ≤ x.sent, [.field 59 144, .silent 60, .silent 61]⟩

theorem checkSentMin_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 212 222 (live59 entry.context) (live62 entry.context)
      (checkSentMin (cfg entry.context)) 3 := by
  refine ⟨by change Checked [.field 59 144, .silent 60, .silent 61] 3; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2⟩ := regs
  let s59 := writeAt c s 216 .a6 (word (cfg c).sent)
  have at59 := writeAtSite start 216 .a6 (word (cfg c).sent)
  have step59 : BeforeReturn s [readEvent c 59 c.configPtr 144] s59 :=
    configLoad h room 59 start ra0 .a6 144 (by decide) (by decide) (by decide) rfl rfl rfl
  let s60 := writeAt c s59 218 .a7 16
  have at60 := writeAtSite at59 218 .a7 16
  have step60 : BeforeReturn s59 [plain c 60] s60 :=
    retireSilent h (site 60) (siteListed 60) at59 rfl rfl .a7 16
      (regAddi 16 .zero .a7 0 rfl rfl)
  let s61 := branchAt c s60 222 290 (Test.below.taken (word (cfg c).sent) 16)
  have at61 := branchAtSite at60 222 290 (Test.below.taken (word (cfg c).sent) 16)
  have step61 : BeforeReturn s60 [plain c 61] s61 :=
    retireSilentBranch h (site 61) (siteListed 61) at60 rfl 290 (by decide) 72 (by decide)
      .a6 .a7 .below (word (cfg c).sent) 16 (by (try dsimp only [s60, s59]); layout_reg) (by (try dsimp only [s60, s59]); layout_reg) rfl
  have small : (cfg c).sent < 2^64 := cfgBound c 144
  have correct : (16 ≤ (cfg c).sent) ↔ (Test.below.taken (word (cfg c).sent) 16) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (16 : Address) = 16 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at61 correct
  refine ⟨s61, step59.join (step60.join (step61)), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s61, s60, s59, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s61, s60, s59] <;> layout_reg <;> first | assumption | rfl

def live64 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkSentMax (x : Config) : Check :=
  ⟨x.sent ≤ 2^16, [.silent 62, .silent 63]⟩

theorem checkSentMax_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (_room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 222 228 (live62 entry.context) (live64 entry.context)
      (checkSentMax (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.silent 62, .silent 63] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2, ra6⟩ := regs
  let s62 := writeAt c s 224 .a7 65536
  have at62 := writeAtSite start 224 .a7 65536
  have step62 : BeforeReturn s [plain c 62] s62 :=
    retireSilent h (site 62) (siteListed 62) start rfl rfl .a7 65536
      (regLui 16 .a7 rfl)
  let s63 := branchAt c s62 228 290 (Test.below.taken 65536 (word (cfg c).sent))
  have at63 := branchAtSite at62 228 290 (Test.below.taken 65536 (word (cfg c).sent))
  have step63 : BeforeReturn s62 [plain c 63] s63 :=
    retireSilentBranch h (site 63) (siteListed 63) at62 rfl 290 (by decide) 66 (by decide)
      .a7 .a6 .below 65536 (word (cfg c).sent) (by (try dsimp only [s62]); layout_reg) (by (try dsimp only [s62]); layout_reg; exact ra6) rfl
  have small : (cfg c).sent < 2^64 := cfgBound c 144
  have correct : ((cfg c).sent ≤ 2^16) ↔ (Test.below.taken 65536 (word (cfg c).sent)) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (65536 : Address) = 65536 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at63 correct
  refine ⟨s63, step62.join (step63), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s63, s62, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s63, s62] <;> layout_reg <;> first | assumption | rfl


end Quic.Layout.RISCV64

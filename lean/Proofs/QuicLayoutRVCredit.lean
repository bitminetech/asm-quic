import Proofs.QuicLayoutRVLimits

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
attribute [local irreducible] readWord byteAt word
set_option linter.unusedSimpArgs false

def live47 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes) ∧
  Arg.a7.read s = some 1152921504606846976

def checkMaxData (x : Config) : Check :=
  ⟨x.maxData < 2^60, [.silent 43, .silent 44, .field 45 104, .silent 46]⟩

theorem checkMaxData_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 154 166 (live43 entry.context) (live47 entry.context)
      (checkMaxData (cfg entry.context)) 4 := by
  refine ⟨by change Checked [.silent 43, .silent 44, .field 45 104, .silent 46] 4; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2⟩ := regs
  let s43 := writeAt c s 156 .a7 1
  have at43 := writeAtSite start 156 .a7 1
  have step43 : BeforeReturn s [plain c 43] s43 :=
    retireSilent h (site 43) (siteListed 43) start rfl rfl .a7 1
      (regAddi 1 .zero .a7 0 rfl rfl)
  let s44 := writeAt c s43 158 .a7 1152921504606846976
  have at44 := writeAtSite at43 158 .a7 1152921504606846976
  have step44 : BeforeReturn s43 [plain c 44] s44 :=
    retireSilent h (site 44) (siteListed 44) at43 rfl rfl .a7 1152921504606846976
      (regShift 60 .a7 1 (by (try dsimp only [s43]); layout_reg) rfl)
  let s45 := writeAt c s44 162 .a6 (word (cfg c).maxData)
  have at45 := writeAtSite at44 162 .a6 (word (cfg c).maxData)
  have step45 : BeforeReturn s44 [readEvent c 45 c.configPtr 104] s45 :=
    configLoad h room 45 at44 (by (try dsimp only [s44, s43]); layout_reg; exact ra0) .a6 104 (by decide) (by decide) (by decide) rfl rfl rfl
  let s46 := branchAt c s45 166 290 (Test.atLeast.taken (word (cfg c).maxData) 1152921504606846976)
  have at46 := branchAtSite at45 166 290 (Test.atLeast.taken (word (cfg c).maxData) 1152921504606846976)
  have step46 : BeforeReturn s45 [plain c 46] s46 :=
    retireSilentBranch h (site 46) (siteListed 46) at45 rfl 290 (by decide) 128 (by decide)
      .a6 .a7 .atLeast (word (cfg c).maxData) 1152921504606846976 (by (try dsimp only [s45, s44, s43]); layout_reg) (by (try dsimp only [s45, s44, s43]); layout_reg) rfl
  have small : (cfg c).maxData < 2^64 := cfgBound c 104
  have correct : ((cfg c).maxData < 2^60) ↔ (Test.atLeast.taken (word (cfg c).maxData) 1152921504606846976) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1152921504606846976 : Address) = 1152921504606846976 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at46 correct
  refine ⟨s46, step43.join (step44.join (step45.join (step46))), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s46, s45, s44, s43, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s46, s45, s44, s43] <;> layout_reg <;> first | assumption | rfl

def live49 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes) ∧
  Arg.a7.read s = some 1152921504606846976

def checkStreamData (x : Config) : Check :=
  ⟨x.streamData < 2^60, [.field 47 112, .silent 48]⟩

theorem checkStreamData_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 166 174 (live47 entry.context) (live49 entry.context)
      (checkStreamData (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.field 47 112, .silent 48] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2, ra7⟩ := regs
  let s47 := writeAt c s 170 .a6 (word (cfg c).streamData)
  have at47 := writeAtSite start 170 .a6 (word (cfg c).streamData)
  have step47 : BeforeReturn s [readEvent c 47 c.configPtr 112] s47 :=
    configLoad h room 47 start ra0 .a6 112 (by decide) (by decide) (by decide) rfl rfl rfl
  let s48 := branchAt c s47 174 290 (Test.atLeast.taken (word (cfg c).streamData) 1152921504606846976)
  have at48 := branchAtSite at47 174 290 (Test.atLeast.taken (word (cfg c).streamData) 1152921504606846976)
  have step48 : BeforeReturn s47 [plain c 48] s48 :=
    retireSilentBranch h (site 48) (siteListed 48) at47 rfl 290 (by decide) 120 (by decide)
      .a6 .a7 .atLeast (word (cfg c).streamData) 1152921504606846976 (by (try dsimp only [s47]); layout_reg) (by (try dsimp only [s47]); layout_reg; exact ra7) rfl
  have small : (cfg c).streamData < 2^64 := cfgBound c 112
  have correct : ((cfg c).streamData < 2^60) ↔ (Test.atLeast.taken (word (cfg c).streamData) 1152921504606846976) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1152921504606846976 : Address) = 1152921504606846976 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at48 correct
  refine ⟨s48, step47.join (step48), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s48, s47, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s48, s47] <;> layout_reg <;> first | assumption | rfl

def live51 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkMaxStreams (x : Config) : Check :=
  ⟨x.maxStreams < 2^60, [.field 49 120, .silent 50]⟩

theorem checkMaxStreams_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 174 182 (live49 entry.context) (live51 entry.context)
      (checkMaxStreams (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.field 49 120, .silent 50] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2, ra7⟩ := regs
  let s49 := writeAt c s 178 .a6 (word (cfg c).maxStreams)
  have at49 := writeAtSite start 178 .a6 (word (cfg c).maxStreams)
  have step49 : BeforeReturn s [readEvent c 49 c.configPtr 120] s49 :=
    configLoad h room 49 start ra0 .a6 120 (by decide) (by decide) (by decide) rfl rfl rfl
  let s50 := branchAt c s49 182 290 (Test.atLeast.taken (word (cfg c).maxStreams) 1152921504606846976)
  have at50 := branchAtSite at49 182 290 (Test.atLeast.taken (word (cfg c).maxStreams) 1152921504606846976)
  have step50 : BeforeReturn s49 [plain c 50] s50 :=
    retireSilentBranch h (site 50) (siteListed 50) at49 rfl 290 (by decide) 112 (by decide)
      .a6 .a7 .atLeast (word (cfg c).maxStreams) 1152921504606846976 (by (try dsimp only [s49]); layout_reg) (by (try dsimp only [s49]); layout_reg; exact ra7) rfl
  have small : (cfg c).maxStreams < 2^64 := cfgBound c 120
  have correct : ((cfg c).maxStreams < 2^60) ↔ (Test.atLeast.taken (word (cfg c).maxStreams) 1152921504606846976) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1152921504606846976 : Address) = 1152921504606846976 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at50 correct
  refine ⟨s50, step49.join (step50), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s50, s49, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s50, s49] <;> layout_reg <;> first | assumption | rfl

def live53 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkQueue (x : Config) : Check :=
  ⟨0 < x.streamQueue, [.field 51 128, .silent 52]⟩

theorem checkQueue_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 182 190 (live51 entry.context) (live53 entry.context)
      (checkQueue (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.field 51 128, .silent 52] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2⟩ := regs
  let s51 := writeAt c s 186 .a6 (word (cfg c).streamQueue)
  have at51 := writeAtSite start 186 .a6 (word (cfg c).streamQueue)
  have step51 : BeforeReturn s [readEvent c 51 c.configPtr 128] s51 :=
    configLoad h room 51 start ra0 .a6 128 (by decide) (by decide) (by decide) rfl rfl rfl
  let s52 := branchAt c s51 190 290 (Test.equal.taken (word (cfg c).streamQueue) 0)
  have at52 := branchAtSite at51 190 290 (Test.equal.taken (word (cfg c).streamQueue) 0)
  have step52 : BeforeReturn s51 [plain c 52] s52 :=
    retireSilentBranch h (site 52) (siteListed 52) at51 rfl 290 (by decide) 104 (by decide)
      .a6 .zero .equal (word (cfg c).streamQueue) 0 (by (try dsimp only [s51]); layout_reg) rfl rfl
  have small : (cfg c).streamQueue < 2^64 := cfgBound c 128
  have correct : (0 < (cfg c).streamQueue) ↔ (Test.equal.taken (word (cfg c).streamQueue) 0) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (0 : Address) = 0 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at52 correct
  refine ⟨s52, step51.join (step52), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s52, s51, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s52, s51] <;> layout_reg <;> first | assumption | rfl


end Quic.Layout.RISCV64

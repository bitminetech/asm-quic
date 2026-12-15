import Proofs.QuicLayoutRVCheck

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
attribute [local irreducible] readWord byteAt word
set_option linter.unusedSimpArgs false

def live6 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr

def live9 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr

def checkSize (x : Config) : Check :=
  ⟨192 ≤ x.size, [.field 6 0, .silent 7, .silent 8]⟩

theorem checkSize_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 24 36 (live6 entry.context) (live9 entry.context)
      (checkSize (cfg entry.context)) 3 := by
  refine ⟨by change Checked [.field 6 0, .silent 7, .silent 8] 3; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2⟩ := regs
  let s6 := writeAt c s 28 .t0 (word (cfg c).size)
  have at6 := writeAtSite start 28 .t0 (word (cfg c).size)
  have step6 : BeforeReturn s [readEvent c 6 c.configPtr 0] s6 :=
    configLoad h room 6 start ra0 .t0 0 (by decide) (by decide) (by decide) rfl rfl rfl
  let s7 := writeAt c s6 32 .t1 192
  have at7 := writeAtSite at6 32 .t1 192
  have step7 : BeforeReturn s6 [plain c 7] s7 :=
    retireSilent h (site 7) (siteListed 7) at6 rfl rfl .t1 192
      (regAddi 192 .zero .t1 0 rfl rfl)
  let s8 := branchAt c s7 36 290 (Test.below.taken (word (cfg c).size) 192)
  have at8 := branchAtSite at7 36 290 (Test.below.taken (word (cfg c).size) 192)
  have step8 : BeforeReturn s7 [plain c 8] s8 :=
    retireSilentBranch h (site 8) (siteListed 8) at7 rfl 290 (by decide) 258 (by decide)
      .t0 .t1 .below (word (cfg c).size) 192 (by (try dsimp only [s7, s6]); layout_reg) (by (try dsimp only [s7, s6]); layout_reg) rfl
  have small : (cfg c).size < 2^64 := cfgBound c 0
  have correct : (192 ≤ (cfg c).size) ↔ (Test.below.taken (word (cfg c).size) 192) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (192 : Address) = 192 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at8 correct
  refine ⟨s8, step6.join (step7.join (step8)), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s8, s7, s6, memory_branchAt, memory_writeAt]
  · refine ⟨(by (try dsimp only [s8, s7, s6]); layout_reg; exact ra0), (by (try dsimp only [s8, s7, s6]); layout_reg; exact ra2)⟩

def live12 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr

def checkVersion (x : Config) : Check :=
  ⟨x.version = 1, [.field 9 8, .silent 10, .silent 11]⟩

theorem checkVersion_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 36 46 (live9 entry.context) (live12 entry.context)
      (checkVersion (cfg entry.context)) 3 := by
  refine ⟨by change Checked [.field 9 8, .silent 10, .silent 11] 3; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2⟩ := regs
  let s9 := writeAt c s 40 .t0 (word (cfg c).version)
  have at9 := writeAtSite start 40 .t0 (word (cfg c).version)
  have step9 : BeforeReturn s [readEvent c 9 c.configPtr 8] s9 :=
    configLoad h room 9 start ra0 .t0 8 (by decide) (by decide) (by decide) rfl rfl rfl
  let s10 := writeAt c s9 42 .t1 1
  have at10 := writeAtSite at9 42 .t1 1
  have step10 : BeforeReturn s9 [plain c 10] s10 :=
    retireSilent h (site 10) (siteListed 10) at9 rfl rfl .t1 1
      (regAddi 1 .zero .t1 0 rfl rfl)
  let s11 := branchAt c s10 46 290 (Test.different.taken (word (cfg c).version) 1)
  have at11 := branchAtSite at10 46 290 (Test.different.taken (word (cfg c).version) 1)
  have step11 : BeforeReturn s10 [plain c 11] s11 :=
    retireSilentBranch h (site 11) (siteListed 11) at10 rfl 290 (by decide) 248 (by decide)
      .t0 .t1 .different (word (cfg c).version) 1 (by (try dsimp only [s10, s9]); layout_reg) (by (try dsimp only [s10, s9]); layout_reg) rfl
  have small : (cfg c).version < 2^64 := cfgBound c 8
  have correct : ((cfg c).version = 1) ↔ (Test.different.taken (word (cfg c).version) 1) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1 : Address) = 1 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at11 correct
  refine ⟨s11, step9.join (step10.join (step11)), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s11, s10, s9, memory_branchAt, memory_writeAt]
  · refine ⟨(by (try dsimp only [s11, s10, s9]); layout_reg; exact ra0), (by (try dsimp only [s11, s10, s9]); layout_reg; exact ra2)⟩


end Quic.Layout.RISCV64

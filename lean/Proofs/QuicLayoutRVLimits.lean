import Proofs.QuicLayoutRVCounts

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
attribute [local irreducible] readWord byteAt word
set_option linter.unusedSimpArgs false

private theorem regAnd {c : Context} {s : RAMMachine} {row : InstructionSite}
    (src rhs dst : Arg) (v w : Address) (a : src.read s = some v) (b : rhs.read s = some w)
    (instruction : expand row.instruction = .RTYPE (rhs.index, src.index, dst.index, .AND)) :
    (executeSite row.instruction).run (staged c s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (dst.write (staged c s (row.offset + row.encoding.width))
        (v &&& w)) := by
  rw [executeSite, instruction]
  exact andReg _ src rhs dst v w ((readArg_atNext _ _ _).trans a) ((readArg_atNext _ _ _).trans b)

private theorem powerCorrect {n : Nat} (small : n < 2^64) :
    n &&& (n - 1) = 0 ↔
      Test.different.taken (word n &&& (word n + 0xffffffffffffffff#64)) 0 = false := by
  by_cases zero : n = 0
  · subst n
    unfold word
    decide +kernel
  have exactTest := powerTest_exact (word n) (by rw [sized small]; omega)
  rw [sized small, BitVec.sub_eq_add_neg] at exactTest
  simp [Test.taken]
  exact exactTest.symm

def live34 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkPower (x : Config) : Check :=
  ⟨x.heapBytes &&& (x.heapBytes - 1) = 0, [.silent 31, .silent 32, .silent 33]⟩

theorem checkPower_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (_room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 110 122 (live31 entry.context) (live34 entry.context)
      (checkPower (cfg entry.context)) 3 := by
  refine ⟨by change Checked [.silent 31, .silent 32, .silent 33] 3; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2⟩ := regs
  let s31 := writeAt c s 114 .a6 ((word (cfg c).heapBytes) + 0xffffffffffffffff#64)
  have at31 := writeAtSite start 114 .a6 ((word (cfg c).heapBytes) + 0xffffffffffffffff#64)
  have step31 : BeforeReturn s [plain c 31] s31 :=
    retireSilent h (site 31) (siteListed 31) start rfl rfl .a6 ((word (cfg c).heapBytes) + 0xffffffffffffffff#64)
      (regAddi (-1) .t2 .a6 (word (cfg c).heapBytes) rt2 rfl)
  let s32 := writeAt c s31 118 .a6 ((word (cfg c).heapBytes) &&& ((word (cfg c).heapBytes) + 0xffffffffffffffff#64))
  have at32 := writeAtSite at31 118 .a6 ((word (cfg c).heapBytes) &&& ((word (cfg c).heapBytes) + 0xffffffffffffffff#64))
  have step32 : BeforeReturn s31 [plain c 32] s32 :=
    retireSilent h (site 32) (siteListed 32) at31 rfl rfl .a6 ((word (cfg c).heapBytes) &&& ((word (cfg c).heapBytes) + 0xffffffffffffffff#64))
      (regAnd .t2 .a6 .a6 (word (cfg c).heapBytes) ((word (cfg c).heapBytes) + 0xffffffffffffffff#64) (by (try dsimp only [s31]); layout_reg; exact rt2) (by (try dsimp only [s31]); layout_reg) rfl)
  let s33 := branchAt c s32 122 290 (Test.different.taken ((word (cfg c).heapBytes) &&& ((word (cfg c).heapBytes) + 0xffffffffffffffff#64)) 0)
  have at33 := branchAtSite at32 122 290 (Test.different.taken ((word (cfg c).heapBytes) &&& ((word (cfg c).heapBytes) + 0xffffffffffffffff#64)) 0)
  have step33 : BeforeReturn s32 [plain c 33] s33 :=
    retireSilentBranch h (site 33) (siteListed 33) at32 rfl 290 (by decide) 172 (by decide)
      .a6 .zero .different ((word (cfg c).heapBytes) &&& ((word (cfg c).heapBytes) + 0xffffffffffffffff#64)) 0 (by (try dsimp only [s32, s31]); layout_reg) rfl rfl
  have small : (cfg c).heapBytes < 2^64 := cfgBound c 72
  have correct : ((cfg c).heapBytes &&& ((cfg c).heapBytes - 1) = 0) ↔ (Test.different.taken ((word (cfg c).heapBytes) &&& ((word (cfg c).heapBytes) + 0xffffffffffffffff#64)) 0) = false := by
    exact powerCorrect small
  obtain ⟨yes, no⟩ := branchResult at33 correct
  refine ⟨s33, step31.join (step32.join (step33)), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s33, s32, s31, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s33, s32, s31] <;> layout_reg <;> first | assumption | rfl

def live38 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes) ∧
  Arg.a7.read s = some 1099511627776

def checkIdle (x : Config) : Check :=
  ⟨x.idle < 2^40, [.field 34 80, .silent 35, .silent 36, .silent 37]⟩

theorem checkIdle_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 122 134 (live34 entry.context) (live38 entry.context)
      (checkIdle (cfg entry.context)) 4 := by
  refine ⟨by change Checked [.field 34 80, .silent 35, .silent 36, .silent 37] 4; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2⟩ := regs
  let s34 := writeAt c s 126 .a6 (word (cfg c).idle)
  have at34 := writeAtSite start 126 .a6 (word (cfg c).idle)
  have step34 : BeforeReturn s [readEvent c 34 c.configPtr 80] s34 :=
    configLoad h room 34 start ra0 .a6 80 (by decide) (by decide) (by decide) rfl rfl rfl
  let s35 := writeAt c s34 128 .a7 1
  have at35 := writeAtSite at34 128 .a7 1
  have step35 : BeforeReturn s34 [plain c 35] s35 :=
    retireSilent h (site 35) (siteListed 35) at34 rfl rfl .a7 1
      (regAddi 1 .zero .a7 0 rfl rfl)
  let s36 := writeAt c s35 130 .a7 1099511627776
  have at36 := writeAtSite at35 130 .a7 1099511627776
  have step36 : BeforeReturn s35 [plain c 36] s36 :=
    retireSilent h (site 36) (siteListed 36) at35 rfl rfl .a7 1099511627776
      (regShift 40 .a7 1 (by (try dsimp only [s35, s34]); layout_reg) rfl)
  let s37 := branchAt c s36 134 290 (Test.atLeast.taken (word (cfg c).idle) 1099511627776)
  have at37 := branchAtSite at36 134 290 (Test.atLeast.taken (word (cfg c).idle) 1099511627776)
  have step37 : BeforeReturn s36 [plain c 37] s37 :=
    retireSilentBranch h (site 37) (siteListed 37) at36 rfl 290 (by decide) 160 (by decide)
      .a6 .a7 .atLeast (word (cfg c).idle) 1099511627776 (by (try dsimp only [s36, s35, s34]); layout_reg) (by (try dsimp only [s36, s35, s34]); layout_reg) rfl
  have small : (cfg c).idle < 2^64 := cfgBound c 80
  have correct : ((cfg c).idle < 2^40) ↔ (Test.atLeast.taken (word (cfg c).idle) 1099511627776) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1099511627776 : Address) = 1099511627776 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at37 correct
  refine ⟨s37, step34.join (step35.join (step36.join (step37))), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s37, s36, s35, s34, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s37, s36, s35, s34] <;> layout_reg <;> first | assumption | rfl

def live40 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes) ∧
  Arg.a7.read s = some 1099511627776 ∧
  Arg.a6.read s = some (word (cfg c).handshake)

def checkHandshakePositive (x : Config) : Check :=
  ⟨0 < x.handshake, [.field 38 88, .silent 39]⟩

theorem checkHandshakePositive_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 134 142 (live38 entry.context) (live40 entry.context)
      (checkHandshakePositive (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.field 38 88, .silent 39] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2, ra7⟩ := regs
  let s38 := writeAt c s 138 .a6 (word (cfg c).handshake)
  have at38 := writeAtSite start 138 .a6 (word (cfg c).handshake)
  have step38 : BeforeReturn s [readEvent c 38 c.configPtr 88] s38 :=
    configLoad h room 38 start ra0 .a6 88 (by decide) (by decide) (by decide) rfl rfl rfl
  let s39 := branchAt c s38 142 290 (Test.equal.taken (word (cfg c).handshake) 0)
  have at39 := branchAtSite at38 142 290 (Test.equal.taken (word (cfg c).handshake) 0)
  have step39 : BeforeReturn s38 [plain c 39] s39 :=
    retireSilentBranch h (site 39) (siteListed 39) at38 rfl 290 (by decide) 152 (by decide)
      .a6 .zero .equal (word (cfg c).handshake) 0 (by (try dsimp only [s38]); layout_reg) rfl rfl
  have small : (cfg c).handshake < 2^64 := cfgBound c 88
  have correct : (0 < (cfg c).handshake) ↔ (Test.equal.taken (word (cfg c).handshake) 0) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (0 : Address) = 0 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at39 correct
  refine ⟨s39, step38.join (step39), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s39, s38, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s39, s38] <;> layout_reg <;> first | assumption | rfl

def live41 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes) ∧
  Arg.a7.read s = some 1099511627776

def checkHandshakeBound (x : Config) : Check :=
  ⟨x.handshake < 2^40, [.silent 40]⟩

theorem checkHandshakeBound_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (_room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 142 146 (live40 entry.context) (live41 entry.context)
      (checkHandshakeBound (cfg entry.context)) 1 := by
  refine ⟨by change Checked [.silent 40] 1; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2, ra7, ra6⟩ := regs
  let s40 := branchAt c s 146 290 (Test.atLeast.taken (word (cfg c).handshake) 1099511627776)
  have at40 := branchAtSite start 146 290 (Test.atLeast.taken (word (cfg c).handshake) 1099511627776)
  have step40 : BeforeReturn s [plain c 40] s40 :=
    retireSilentBranch h (site 40) (siteListed 40) start rfl 290 (by decide) 148 (by decide)
      .a6 .a7 .atLeast (word (cfg c).handshake) 1099511627776 ra6 ra7 rfl
  have small : (cfg c).handshake < 2^64 := cfgBound c 88
  have correct : ((cfg c).handshake < 2^40) ↔ (Test.atLeast.taken (word (cfg c).handshake) 1099511627776) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1099511627776 : Address) = 1099511627776 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at40 correct
  refine ⟨s40, step40, ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s40, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s40] <;> layout_reg <;> first | assumption | rfl

def live43 (c : Context) (s : RAMMachine) : Prop :=
  Arg.a0.read s = some c.configPtr ∧
  Arg.a2.read s = some c.outputPtr ∧
  Arg.t0.read s = some (word (cfg c).connections) ∧
  Arg.t1.read s = some (word (cfg c).streams) ∧
  Arg.t2.read s = some (word (cfg c).heapBytes)

def checkKeepAlive (x : Config) : Check :=
  ⟨x.keepAlive < 2^40, [.field 41 96, .silent 42]⟩

theorem checkKeepAlive_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 146 154 (live41 entry.context) (live43 entry.context)
      (checkKeepAlive (cfg entry.context)) 2 := by
  refine ⟨by change Checked [.field 41 96, .silent 42] 2; decide +kernel, ?_⟩
  intro s start regs
  let c := entry.context
  obtain ⟨ra0, ra2, rt0, rt1, rt2, ra7⟩ := regs
  let s41 := writeAt c s 150 .a6 (word (cfg c).keepAlive)
  have at41 := writeAtSite start 150 .a6 (word (cfg c).keepAlive)
  have step41 : BeforeReturn s [readEvent c 41 c.configPtr 96] s41 :=
    configLoad h room 41 start ra0 .a6 96 (by decide) (by decide) (by decide) rfl rfl rfl
  let s42 := branchAt c s41 154 290 (Test.atLeast.taken (word (cfg c).keepAlive) 1099511627776)
  have at42 := branchAtSite at41 154 290 (Test.atLeast.taken (word (cfg c).keepAlive) 1099511627776)
  have step42 : BeforeReturn s41 [plain c 42] s42 :=
    retireSilentBranch h (site 42) (siteListed 42) at41 rfl 290 (by decide) 140 (by decide)
      .a6 .a7 .atLeast (word (cfg c).keepAlive) 1099511627776 (by (try dsimp only [s41]); layout_reg) (by (try dsimp only [s41]); layout_reg; exact ra7) rfl
  have small : (cfg c).keepAlive < 2^64 := cfgBound c 96
  have correct : ((cfg c).keepAlive < 2^40) ↔ (Test.atLeast.taken (word (cfg c).keepAlive) 1099511627776) = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small, show BitVec.toNat (1099511627776 : Address) = 1099511627776 by decide]
    omega
  obtain ⟨yes, no⟩ := branchResult at42 correct
  refine ⟨s42, step41.join (step42), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [s42, s41, memory_branchAt, memory_writeAt]
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [s42, s41] <;> layout_reg <;> first | assumption | rfl


end Quic.Layout.RISCV64

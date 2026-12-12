import Proofs.QuicLayoutRVSteps

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 250000
set_option linter.unusedSimpArgs false

def plain (c : Context) (i : SiteIndex) : Observation :=
  certifiedObservation c (site i) [] []

def readEvent (c : Context) (i : SiteIndex) (base : Address)
    (offset : Nat) : Observation :=
  certifiedObservation c (site i) [⟨.read, base + BitVec.ofNat 64 offset, 8⟩] []

def writeEvent (c : Context) (i : SiteIndex) (offset : Nat) : Observation :=
  certifiedObservation c (site i) [] [⟨.write, c.outputPtr + BitVec.ofNat 64 offset, 8⟩]

macro "layout_reg" : tactic =>
  `(tactic| simp (config := { decide := true }) only
    [writeAtRegister, branchRegister, storeRegister, ↓reduceIte, reduceCtorEq,
      false_and, true_and, and_true, and_false, not_false_eq_true, not_true_eq_false])

theorem regAddi {c : Context} {s : RAMMachine} {row : InstructionSite}
    (imm : BitVec 12) (src dst : Arg) (word : Address) (source : src.read s = some word)
    (instruction : expand row.instruction = .ITYPE (imm, src.index, dst.index, .ADDI)) :
    (executeSite row.instruction).run (staged c s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (dst.write (staged c s (row.offset + row.encoding.width))
        (word + imm.signExtend 64)) := by
  rw [executeSite, instruction]
  exact addi _ imm src dst word ((readArg_atNext _ _ _).trans source)

theorem mappedWord_bound (c : Context) (base : Address) (off : Nat) :
    readWord (byteAt c base) off < 2^64 := by
  rw [mappedWord]
  exact BitVec.isLt _

def extentTrace (c : Context) (output : Bool) : List Observation :=
  if output then [readEvent c 0 c.extentPtr 8, plain c 1, plain c 2]
  else [readEvent c 3 c.extentPtr 0, plain c 4, plain c 5]

private theorem outExtentStage {entry : State} {load : Load .linuxRV} (h : Entry load entry) :
    let room := BitVec.ofNat 64 (readWord (byteAt entry.context entry.context.extentPtr) 8)
    ∃ t, BeforeReturn entry.machine (extentTrace entry.context true) t ∧
      AtSite entry.context t (if Test.below.taken room 32 then 286 else 12) ∧
      t.mem = entry.machine.mem ∧
      Arg.a0.read t = some entry.context.configPtr ∧
      Arg.a1.read t = some entry.context.extentPtr ∧
      Arg.a2.read t = some entry.context.outputPtr := by
  let c := entry.context
  let start := entrySite h
  have ptr : Arg.a1.read entry.machine = some c.extentPtr := by rw [h.initial]; exact h.extentReg
  let room := BitVec.ofNat 64 (readWord (byteAt c c.extentPtr) 8)
  let a := writeAt c entry.machine 4 .t0 room
  let b := writeAt c a 8 .t1 32
  let taken := Test.below.taken room 32
  let t := branchAt c b 12 286 taken
  have stayA : AtSite c a 4 := writeAtSite start 4 .t0 room
  have stayB : AtSite c b 8 := writeAtSite stayA 8 .t1 32
  have stayT := branchAtSite stayB 12 286 taken
  have stepA : BeforeReturn entry.machine [readEvent c 0 c.extentPtr 8] a :=
    retireLoad h (site 0) (siteListed 0) start rfl .a1 .t0 c.extentPtr ptr 8 8 rfl
      (alignedWord _ h.extentAligned _ (by decide)) (h.extentWord 8 (Or.inr rfl)) rfl
  have stepB : BeforeReturn a [plain c 1] b :=
    retireSilent h (site 1) (siteListed 1) stayA rfl rfl .t1 32
      (regAddi 32 .zero .t1 0 rfl rfl)
  have rx : Arg.t0.read b = some room := by dsimp only [b,a]; layout_reg
  have ry : Arg.t1.read b = some 32 := by dsimp only [b]; layout_reg
  have stepT : BeforeReturn b [plain c 2] t :=
    retireSilentBranch h (site 2) (siteListed 2) stayB rfl 286 (by decide) 278 (by decide)
      .t0 .t1 .below room 32 rx ry rfl
  refine ⟨t, stepA.join (stepB.join stepT), stayT, ?_, ?_, ?_, ?_⟩
  · simp only [t, b, a, memory_branchAt, memory_writeAt]
  · dsimp only [t,b,a]
    layout_reg
    rw [h.initial]
    exact h.configReg
  · dsimp only [t,b,a]
    layout_reg
    exact ptr
  · dsimp only [t,b,a]
    layout_reg
    rw [h.initial]
    exact h.outputReg

private theorem inExtentStage {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (start : AtSite entry.context s 12)
    (cfg : Arg.a0.read s = some entry.context.configPtr)
    (ptr : Arg.a1.read s = some entry.context.extentPtr)
    (out : Arg.a2.read s = some entry.context.outputPtr) :
    let room := BitVec.ofNat 64 (readWord (byteAt entry.context entry.context.extentPtr) 0)
    ∃ t, BeforeReturn s (extentTrace entry.context false) t ∧
      AtSite entry.context t (if Test.below.taken room 192 then 290 else 24) ∧
      t.mem = s.mem ∧
      Arg.a0.read t = some entry.context.configPtr ∧ Arg.a2.read t = some entry.context.outputPtr := by
  let c := entry.context
  let room := BitVec.ofNat 64 (readWord (byteAt c c.extentPtr) 0)
  let a := writeAt c s 16 .t0 room
  let b := writeAt c a 20 .t1 192
  let taken := Test.below.taken room 192
  let t := branchAt c b 24 290 taken
  have stayA : AtSite c a 16 := writeAtSite start 16 .t0 room
  have stayB : AtSite c b 20 := writeAtSite stayA 20 .t1 192
  have stayT := branchAtSite stayB 24 290 taken
  have stepA : BeforeReturn s [readEvent c 3 c.extentPtr 0] a :=
    retireLoad h (site 3) (siteListed 3) start rfl .a1 .t0 c.extentPtr ptr 0 0 rfl
      (alignedWord _ h.extentAligned _ (by decide)) (h.extentWord 0 (Or.inl rfl)) rfl
  have stepB : BeforeReturn a [plain c 4] b :=
    retireSilent h (site 4) (siteListed 4) stayA rfl rfl .t1 192
      (regAddi 192 .zero .t1 0 rfl rfl)
  have rx : Arg.t0.read b = some room := by dsimp only [b,a]; layout_reg
  have ry : Arg.t1.read b = some 192 := by dsimp only [b]; layout_reg
  have stepT : BeforeReturn b [plain c 5] t :=
    retireSilentBranch h (site 5) (siteListed 5) stayB rfl 290 (by decide) 270 (by decide)
      .t0 .t1 .below room 192 rx ry rfl
  refine ⟨t, stepA.join (stepB.join stepT), stayT, ?_, ?_, ?_⟩
  · simp only [t, b, a, memory_branchAt, memory_writeAt]
  · dsimp only [t,b,a]
    layout_reg
    exact cfg
  · dsimp only [t,b,a]
    layout_reg
    exact out

end Quic.Layout.RISCV64

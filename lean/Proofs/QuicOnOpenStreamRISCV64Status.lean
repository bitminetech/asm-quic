import Proofs.QuicOnOpenStreamRISCV64Installed

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes}

def newTest (p : Buffers) : List Event :=
  [⟨p.entry + 76, 4, []⟩]

theorem newTest_scope (e : Loaded load a) : Scoped .linuxRV a.b (newTest a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 76) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem newTest_0 (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 76)) (value : HasWord s 10 0) :
    ∃ t, Runs a (newTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry 78) ∧ HasWord t 10 0 := by
  have p := c.atPC e (off := 76) pc
  have br := one_branch e p (by decide) (lhs := 10) (rhs := 0) (target := 92)
    .ne 16 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (pc_relative _ _ rfl) (by decide)
  let u := skipStep load.actualEntry 76 s
  have atU : At (a := a) load u 78 := br.2
  refine ⟨u,?_,⟨c.frame.mem atU.frame rfl,c.view,c.spill,
    skip_keeps c.sp (by decide) (by decide),
    skip_keeps c.state (by decide) (by decide),
    skip_keeps c.actions (by decide) (by decide),
    skip_keeps c.event (by decide) (by decide)⟩,rfl,?_,skip_keeps value (by decide) (by decide)⟩
  · have run := br.1
    simp only [observe,e.width] at run
    rw [newTest,e.entry]
    exact run
  · rw [e.entry];exact atU.pc

theorem newTest_1 (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 76)) (value : HasWord s 10 1) :
    ∃ t, Runs a (newTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry 92) ∧ HasWord t 10 1 := by
  have p := c.atPC e (off := 76) pc
  have br := one_branch e p (by decide) (lhs := 10) (rhs := 0) (target := 92)
    .ne 16 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (pc_relative _ _ rfl) (by decide)
  let u := jumpStep load.actualEntry 76 s (address load.actualEntry 92)
  have atU : At (a := a) load u 92 := br.2
  refine ⟨u,?_,⟨c.frame.mem atU.frame rfl,c.view,c.spill,
    jump_keeps c.sp (by decide) (by decide),
    jump_keeps c.state (by decide) (by decide),
    jump_keeps c.actions (by decide) (by decide),
    jump_keeps c.event (by decide) (by decide)⟩,rfl,?_,jump_keeps value (by decide) (by decide)⟩
  · have run := br.1
    simp only [observe,e.width] at run
    rw [newTest,e.entry]
    exact run
  · rw [e.entry];exact atU.pc

def appendTest (p : Buffers) : List Event :=
  [⟨p.entry + 112, 4, []⟩]

theorem appendTest_scope (e : Loaded load a) : Scoped .linuxRV a.b (appendTest a.b) := by
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendTest_0 (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 112)) (value : HasWord s 10 0) :
    ∃ t, Runs a (appendTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry 114) ∧ HasWord t 10 0 := by
  have p := c.atPC e (off := 112) pc
  have br := one_branch e p (by decide) (lhs := 10) (rhs := 0) (target := 134)
    .ne 22 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (pc_relative _ _ rfl) (by decide)
  let u := skipStep load.actualEntry 112 s
  have atU : At (a := a) load u 114 := br.2
  refine ⟨u,?_,⟨c.frame.mem atU.frame rfl,c.view,c.spill,
    skip_keeps c.sp (by decide) (by decide),
    skip_keeps c.state (by decide) (by decide),
    skip_keeps c.actions (by decide) (by decide),
    skip_keeps c.event (by decide) (by decide)⟩,rfl,?_,skip_keeps value (by decide) (by decide)⟩
  · have run := br.1
    simp only [observe,e.width] at run
    rw [appendTest,e.entry]
    exact run
  · rw [e.entry];exact atU.pc

theorem appendTest_1 (e : Loaded load a) (c : Control a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 112)) (value : HasWord s 10 1) :
    ∃ t, Runs a (appendTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry 134) ∧ HasWord t 10 1 := by
  have p := c.atPC e (off := 112) pc
  have br := one_branch e p (by decide) (lhs := 10) (rhs := 0) (target := 134)
    .ne 22 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (pc_relative _ _ rfl) (by decide)
  let u := jumpStep load.actualEntry 112 s (address load.actualEntry 134)
  have atU : At (a := a) load u 134 := br.2
  refine ⟨u,?_,⟨c.frame.mem atU.frame rfl,c.view,c.spill,
    jump_keeps c.sp (by decide) (by decide),
    jump_keeps c.state (by decide) (by decide),
    jump_keeps c.actions (by decide) (by decide),
    jump_keeps c.event (by decide) (by decide)⟩,rfl,?_,jump_keeps value (by decide) (by decide)⟩
  · have run := br.1
    simp only [observe,e.width] at run
    rw [appendTest,e.entry]
    exact run
  · rw [e.entry];exact atU.pc

end Quic.OnOpenStream.RISCV64

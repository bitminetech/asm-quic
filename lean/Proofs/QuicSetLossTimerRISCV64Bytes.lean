import Expected.QuicSetLossTimerRISCV64Bytes
import Proofs.QuicSetLossTimerRISCV64Execution
import Proofs.RISCV64WordRAM

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.Space.Registered

private theorem MemoryFrame.trans (a : MemoryFrame lease s t) (b : MemoryFrame lease t u) :
    MemoryFrame lease s u := fun i outside => (b i outside).trans (a i outside)

private theorem memoryFrameEq (h : t.mem = s.mem) : MemoryFrame lease s t := by
  intro i _
  rw [h]

private theorem wordFrame (s : RAMMachine) (physical value : Word)
    (h : WordIn lease physical) : MemoryFrame lease s (patchWord s physical value) := by
  intro i outside
  exact patchWord_outside s physical value i (fun j bound eq => outside (eq ▸ h j bound))

private theorem scratchFrame (s : RAMMachine) (input output index : Word)
    (a : WordIn lease input) (b : WordIn lease output) :
    MemoryFrame lease s (patchWord (patchWord s input index) output (result index)) :=
  (wordFrame s input index a).trans (wordFrame _ output _ b)

private theorem lookupOutputWord (base sp : Word) (s : RAMMachine) (probe : Bool)
    (index physical : Word) (load : Quic.Put24.Contract.Load .linuxRV) (leaf : Quic.Space.RISCV64.State)
    (atLeaf : leaf.machine = afterCall base (lookupPrepared base probe s index sp physical)
        (lookupCallIndex probe))
    (admitted : Quic.Space.RISCV64.Entry load leaf) :
    leaf.context.p.output = sp + 56 := by
  have output := leaf.context.outputReg
  rw [← admitted.initial, atLeaf] at output
  have fixed : (afterCall base (lookupPrepared base probe s index sp physical)
        (lookupCallIndex probe)).regs.get? .x11 = some (sp + 56) := by
    simp (disch := decide) only [afterCall, lookupPrepared, registerAt, setPC, stageAt,
      read_put_other, read_put]
  exact Option.some.inj (output.symm.trans fixed)

private theorem periodOutputWord (p : PeriodComputationEntry base sp conn index space clock s fallback r kind) :
    p.leaf.p.outPtr = sp + 56 := by
  have output := p.leaf.output
  rw [p.entered] at output
  have fixed : (afterCall base (periodPrepared base fallback s conn index sp p.physical)
        (periodCallIndex fallback)).regs.get? .x12 = some (sp + 56) := by
    simp (disch := decide) only [afterCall, periodPrepared, registerAt, setPC, stageAt,
      read_put_other, read_put]
  exact Option.some.inj (output.symm.trans fixed)

abbrev ScratchWrites (sp : Word) (lease : Nat → Prop) : Prop :=
  ∀ (s : RAMMachine) (address physical : Word), address ∈ [sp + 48, sp + 56] →
    OrdinaryWordWrite s address physical → WordIn lease physical

private theorem lossFrame (write : ScratchWrites sp lease)
    {p : LossIterationEntry base sp conn index previous candidate s}
    (run : LossIterationFetched base sp conn index previous candidate s t p) :
    MemoryFrame lease s t := by
  have input := write _ _ _ (by simp) p.scratchRAM
  have exactAddr := lookupOutputWord base sp s false index p.scratch p.load p.leaf p.leafAt p.leafEntry
  have output := write _ _ _ (by rw [exactAddr]; simp) p.leaf.context.output
  obtain ⟨_, _, _, _, _, _, _, _, _, mem⟩ := run
  exact (scratchFrame s p.scratch p.leaf.context.p.physical index input output).trans (memoryFrameEq mem)

private theorem periodFrame (write : ScratchWrites sp lease)
    {p : PeriodComputationEntry base sp conn index space clock s fallback r kind}
    (run : PeriodComputationFetched base sp conn index space clock s t fallback r kind p) :
    MemoryFrame lease s t := by
  have input := write _ _ _ (by simp) p.write
  have output := write _ _ _ (by rw [periodOutputWord p]; simp) p.output.writable
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := run
  split at mem
  · exact ((wordFrame s p.physical kind.id input).trans
      (wordFrame _ p.output.physical _ output)).trans (memoryFrameEq mem)
  · exact (wordFrame s p.physical kind.id input).trans (memoryFrameEq mem)

private theorem probeFrame (write : ScratchWrites sp lease)
    {p : ProbeIterationEntry base sp conn clock previous s r kind}
    (run : ProbeIterationFetched base sp conn clock previous s t r kind p) :
    MemoryFrame lease s t := by
  have input := write _ _ _ (by simp) p.scratchRAM
  have exactAddr := lookupOutputWord base sp s true kind.id p.scratch p.load p.leaf p.leafAt p.leafEntry
  have output := write _ _ _ (by rw [exactAddr]; simp) p.leaf.context.output
  obtain ⟨_, _, gated, _, _, _, _, memory, branches, _⟩ := run
  have frame := (scratchFrame s p.scratch p.leaf.context.p.physical kind.id input output).trans
    (memoryFrameEq memory)
  rcases branches with ⟨_, _, mem⟩ | ⟨_, computed, updated, pto, computation, _, _, mem⟩
  · exact frame.trans (memoryFrameEq mem)
  · exact (frame.trans (periodFrame write computation)).trans (memoryFrameEq mem)

private theorem antiFrame (write : ScratchWrites sp lease)
    (run : AntiDispatchFetched base sp conn clock previous s t r) :
    MemoryFrame lease s t := by
  obtain ⟨gated, _, memory, branches, _⟩ := run
  rcases branches with ⟨_, rfl⟩ | ⟨_, space, computed, pto, computation, _, mem⟩
  · exact memoryFrameEq memory
  · exact ((memoryFrameEq memory).trans (periodFrame write computation)).trans (memoryFrameEq mem)

theorem dispatchFrame (write : ScratchWrites sp lease)
    {entry : DispatchAccess base sp conn clock r s}
    (run : DispatchFetched base sp conn clock r s t entry) :
    MemoryFrame lease s t := by
  obtain ⟨scanned, gated, scan, _, gateMemory, branches, _⟩ := run
  obtain ⟨u, v, next, last, a, b, c⟩ := scan
  have losses := ((lossFrame write a).trans (lossFrame write b)).trans (lossFrame write c)
  have tested := losses.trans (memoryFrameEq gateMemory)
  rcases branches with ⟨_, rfl⟩ | ⟨_, probed, p, probe, anti⟩
  · exact tested
  · obtain ⟨u', v', next', last', d, e, f⟩ := probe
    have probes := ((probeFrame write d).trans (probeFrame write e)).trans (probeFrame write f)
    exact (tested.trans probes).trans (antiFrame write anti)

theorem fetchedDeterministic (a : Fetched base s events t) (b : Fetched base s events u) :
    t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next observation step _ ih =>
    cases b with
    | next _ other following =>
      rw [step] at other
      cases other
      exact ih following

private theorem spillFrame (base sp : Word) (s : RAMMachine)
    (values physical : Nat → Word) (leased : ∀ i, i < 5 → WordIn lease (physical i))
    (n : Nat) (bound : n ≤ 5) :
    MemoryFrame lease s (entrySaved base sp s values physical n) := by
  induction n with
  | zero => exact memoryFrameEq rfl
  | succ n ih =>
    exact (ih (by omega)).trans
      (wordFrame (entrySaved base sp s values physical n) (physical n) (values n)
        (leased n (by omega)))

private theorem entryFrame (prologue : EntryAccess base (stack - 64) conn clock s)
    (write : StackWrites (stack - 64) lease)
    (pc : s.regs.get? .PC = some base) (sp : s.regs.get? .x2 = some stack)
    (con : s.regs.get? .x10 = some conn) (time : s.regs.get? .x11 = some clock)
    (fetched : Fetched base s (entryTrace base (stack - 64)) t) : MemoryFrame lease s t := by
  have setup := prologue.setup
  obtain ⟨execution, _, _, _, _, _, mem⟩ :=
    entry_equal prologue.mapping base stack conn clock prologue.clockPhysical s prologue.values
      prologue.physical pc sp con time prologue.allocate prologue.spill setup.1 setup.2.1
      setup.2.2.1 setup.2.2.2.1 setup.2.2.2.2.1 setup.2.2.2.2.2
  have slots : ∀ i, i < 5 → WordIn lease (prologue.physical i) := by
    intro i bound
    let slot : Fin 5 := ⟨i, bound⟩
    have writeSlot := (prologue.spill slot).2.2.1
    refine write.ordinary _ _ _ ?_ writeSlot
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl <;> simp [stackSlot, slot]
  have saved := spillFrame base (stack - 64) s prologue.values prologue.physical slots 5 (by decide)
  have clockSlot := write.ordinary _ _ _ (by simp) setup.2.2.1
  rw [fetchedDeterministic fetched execution]
  exact (saved.trans (wordFrame _ _ clock clockSlot)).trans (memoryFrameEq mem)

theorem timer_byte_frame_equal : TimerByteFrameExpected := by
  intro base stack conn clock r s lease pc sp con time admission write
  obtain ⟨entered, ready, t, access, exit, entry, body, tail, _, _, _, _, _, _, _, _, finalMem⟩ :=
    timer_execution_equal base stack conn clock r s pc sp con time admission
  have scratch : ScratchWrites (stack - 64) lease := by
    intro state address physical member ordinary
    apply write.ordinary state address physical _ ordinary
    simp at member
    rcases member with rfl | rfl <;> simp
  have readyFrame := (entryFrame admission.prologue write pc sp con time entry).trans (dispatchFrame scratch body)
  refine ⟨entered, ready, t, access, exit, entry, body, tail, readyFrame, ?_, ?_⟩
  · intro i outside
    rw [finalMem, patchWord_outside _ _ _ _ (fun j bound eq => outside (.inr ⟨j, bound, eq⟩))]
    exact readyFrame i (fun inner => outside (.inl inner))
  · intro i bound
    rw [finalMem]
    exact patchWord_byte _ _ _ _ bound

end Quic.SetLossTimer.RISCV64

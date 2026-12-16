import Proofs.RISCV64ResidentWord
import Expected.QuicSetLossTimerRFCRISCV64Bytes
import Proofs.QuicSetLossTimerRFCRISCV64Execution
import Proofs.RISCV64WordRAM

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)
open Quic.Space.Registered

theorem MemoryFrame.trans (a : MemoryFrame lease s t) (b : MemoryFrame lease t u) :
    MemoryFrame lease s u :=
  ⟨(fun i outside => (b.outside i outside).trans (a.outside i outside)),a.retains.trans b.retains⟩

private theorem memoryFrameEq (h : t.mem = s.mem) : MemoryFrame lease s t := by
  constructor
  · intro i _;rw [h]
  · intro i hi;rw [h];exact hi

private theorem wordFrame (s : RAMMachine) (physical value : Word)
    (h : WordIn lease physical) : MemoryFrame lease s (patchWord s physical value) := by
  refine ⟨?_,.patchWordRAM s physical value⟩
  intro i outside
  exact patchWord_outside s physical value i (fun j bound eq => outside (eq ▸ h j bound))

private theorem scratchFrame (s : RAMMachine) (input output index : Word)
    (a : WordIn lease input) (b : WordIn lease output) :
    MemoryFrame lease s (patchWord (patchWord s input index) output (result index)) :=
  (wordFrame s input index a).trans (wordFrame _ output _ b)

private theorem lossFrame (write : ScratchWrites base sp origin lease)
    (atState : Reached base sp origin s)
    {p : LossIterationEntry base sp conn index previous candidate s}
    (run : LossIterationFetched base sp conn index previous candidate s t p) :
    MemoryFrame lease s t := by
  obtain ⟨input,output⟩ := write.loss atState p
  obtain ⟨_, _, _, _, _, _, _, _, _, mem⟩ := run
  exact (scratchFrame s p.scratch p.leaf.context.p.physical index input output).trans (memoryFrameEq mem)

private theorem periodFrame (write : ScratchWrites base sp origin lease)
    (atState : Reached base sp origin s)
    {p : PeriodComputationEntry base sp conn index space clock s fallback r kind}
    (run : PeriodComputationFetched base sp conn index space clock s t fallback r kind p) :
    MemoryFrame lease s t := by
  obtain ⟨input,output⟩ := write.period atState p
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, mem⟩ := run
  split at mem
  · exact ((wordFrame s p.physical kind.id input).trans
      (wordFrame _ p.output.physical _ output)).trans (memoryFrameEq mem)
  · exact (wordFrame s p.physical kind.id input).trans (memoryFrameEq mem)

private theorem probeFrame (write : ScratchWrites base sp origin lease)
    (atState : Reached base sp origin s)
    {p : ProbeIterationEntry base sp conn clock previous s r kind}
    (run : ProbeIterationFetched base sp conn clock previous s t r kind p) :
    MemoryFrame lease s t := by
  obtain ⟨input,output⟩ := write.probe atState p
  obtain ⟨ret, loaded, gated, call, leaf, read, gate, memory, branches, _⟩ := run
  have frame := (scratchFrame s p.scratch p.leaf.context.p.physical kind.id input output).trans
    (memoryFrameEq memory)
  rcases branches with ⟨_, _, mem⟩ | ⟨_, computed, updated, pto, computation, _, _, mem⟩
  · exact frame.trans (memoryFrameEq mem)
  · exact (frame.trans (periodFrame write ((((atState.step call).space leaf.1).step read).step gate) computation)).trans (memoryFrameEq mem)

private theorem antiFrame (write : ScratchWrites base sp origin lease)
    (atState : Reached base sp origin s)
    (run : AntiDispatchFetched base sp conn clock app previous s t cfg) :
    MemoryFrame lease s t := by
  obtain ⟨gated, gate, memory, branches, _⟩ := run
  rcases branches with ⟨_, rfl⟩ | ⟨_, space, computed, pto, computation, _, mem⟩
  · exact memoryFrameEq memory
  · exact ((memoryFrameEq memory).trans (periodFrame write (atState.step gate) computation)).trans (memoryFrameEq mem)

theorem dispatchFrame (write : ScratchWrites base sp origin lease)
    (atState : Reached base sp origin s)
    {entry : DispatchAccess base sp conn clock cfg s}
    (run : DispatchFetched base sp conn clock cfg s t entry) :
    MemoryFrame lease s t := by
  obtain ⟨scanned, gated, scan, gateRun, gateMemory, branches, _⟩ := run
  obtain ⟨u, v, next, last, a, b, c⟩ := scan
  have r1 := atState.loss a
  have r2 := r1.loss b
  have afterGate := (r2.loss c).step gateRun
  have losses := ((lossFrame write atState a).trans (lossFrame write r1 b)).trans (lossFrame write r2 c)
  have tested := losses.trans (memoryFrameEq gateMemory)
  rcases branches with ⟨_, rfl⟩ | ⟨_, checked, creditRun, creditMem, alternatives⟩
  · exact tested
  have credited := tested.trans (memoryFrameEq creditMem)
  rcases alternatives with ⟨_, rfl⟩ | ⟨_, initialized, probed, p, resetRun, resetMem, probe, anti⟩
  · exact credited
  obtain ⟨u', v', next', last', d, e, f⟩ := probe
  have r3 := (afterGate.step creditRun).step resetRun
  have r4 := r3.probe d
  have r5 := r4.probe e
  have probes := ((probeFrame write r3 d).trans (probeFrame write r4 e)).trans (probeFrame write r5 f)
  exact ((credited.trans (memoryFrameEq resetMem)).trans probes).trans (antiFrame write (r5.probe f) anti)

theorem fetchedDeterministic (a : Fetched base s events t) (b : Fetched base s events u) :
    t = u := by
  induction a generalizing u with
  | done => cases b; rfl
  | next observation step _ _ ih =>
    cases b with
    | next _ other _ following =>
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
    have write := wordFrame (entrySaved base sp s values physical n) (physical n) (values n)
      (leased n (by omega))
    exact (ih (by omega)).trans ⟨write.outside,write.retains⟩

theorem entryFrame (prologue : EntryAccess base (stack - 64) conn clock s)
    (write : StackWrites prologue lease)
    (pc : s.regs.get? .PC = some base) (sp : s.regs.get? .x2 = some stack)
    (con : s.regs.get? .x10 = some conn) (time : s.regs.get? .x11 = some clock)
    (fetched : Fetched base s (entryTrace base (stack - 64)) t) : MemoryFrame lease s t := by
  have setup := prologue.setup
  obtain ⟨execution, _, _, _, _, _, mem⟩ :=
    entry_equal prologue.mapping base stack conn clock prologue.clockPhysical s prologue.values
      prologue.physical pc sp con time prologue.allocate prologue.spill setup.1 setup.2.1
      setup.2.2.1 setup.2.2.2.1 setup.2.2.2.2.1 setup.2.2.2.2.2
  have saved := spillFrame base (stack - 64) s prologue.values prologue.physical write.saves 5 (by decide)
  have clockSlot := write.clockSlot
  rw [fetchedDeterministic fetched execution]
  exact (saved.trans (wordFrame _ _ clock clockSlot)).trans (memoryFrameEq mem)

theorem timer_byte_frame_equal : TimerByteFrameExpected := by
  intro base stack conn clock cfg s lease pc sp con time admission write
  obtain ⟨entered, ready, t, access, exit, entry, body, tail, _, _, _, _, _, _, _, _, finalMem⟩ :=
    timer_execution_equal base stack conn clock cfg s pc sp con time admission
  have readyFrame := (entryFrame admission.prologue write pc sp con time entry).trans (dispatchFrame write.scratch (.step .start entry) body)
  refine ⟨entered, ready, t, access, exit, entry, body, tail, readyFrame, ?_, ?_⟩
  · refine ⟨?_,?_⟩
    · intro i outside
      rw [finalMem, patchWord_outside _ _ _ _ (fun j bound eq => outside (.inr ⟨j, bound, eq⟩))]
      exact readyFrame.outside i (fun inner => outside (.inl inner))
    · intro i hi
      rw [finalMem]
      exact (RetainsRAM.patchWordRAM ready _ _) i (readyFrame.retains i hi)
  · intro i bound
    rw [finalMem]
    exact patchWord_byte _ _ _ _ bound

end Quic.SetLossTimer.RFC9002.RISCV64

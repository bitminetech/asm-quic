import Models.RISCV64Resident
import Expected.QuicSetLossTimerRFCRISCV64Execution

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def WordIn (lease : Nat → Prop) (address : Word) : Prop :=
  ∀ i, i < 8 → lease (address + BitVec.ofNat 64 i).toNat

structure MemoryFrame (lease : Nat → Prop) (s t : RAMMachine) : Prop where
  outside : ∀ index, ¬lease index → t.mem[index]? = s.mem[index]?
  retains : RetainsRAM s t

/-- States reached from this invocation through fetched wrapper segments
and its two nested calls. Physical store grants are scoped to those states. -/
inductive Reached (base sp : Word) (origin : RAMMachine) : RAMMachine → Prop where
  | start : Reached base sp origin origin
  | step : Reached base sp origin s → Fetched base s events t → Reached base sp origin t
  | loss {p : LossIterationEntry base sp conn index previous candidate s} :
      Reached base sp origin s → LossIterationFetched base sp conn index previous candidate s t p →
      Reached base sp origin t
  | probe {p : ProbeIterationEntry base sp conn clock previous s r kind} :
      Reached base sp origin s → ProbeIterationFetched base sp conn clock previous s t r kind p →
      Reached base sp origin t
  | space {load : Quic.Put24.Contract.Load .linuxRV} {leaf returned : Quic.Space.RISCV64.State} :
      Reached base sp origin leaf.machine →
      Quic.Space.RISCV64.registered.fetched load leaf events returned → Reached base sp origin returned.machine

structure ScratchWrites (base sp : Word) (origin : RAMMachine) (lease : Nat → Prop) : Prop where
  loss : ∀ {s conn index previous candidate}, Reached base sp origin s →
    ∀ p : LossIterationEntry base sp conn index previous candidate s,
      WordIn lease p.scratch ∧ WordIn lease p.leaf.context.p.physical
  probe : ∀ {s conn clock previous r kind}, Reached base sp origin s →
    ∀ p : ProbeIterationEntry base sp conn clock previous s r kind,
      WordIn lease p.scratch ∧ WordIn lease p.leaf.context.p.physical
  period : ∀ {s conn index space clock fallback r kind}, Reached base sp origin s →
    ∀ p : PeriodComputationEntry base sp conn index space clock s fallback r kind,
      WordIn lease p.physical ∧ WordIn lease p.output.physical

structure StackWrites {base sp conn clock : Word} {s : RAMMachine}
    (start : EntryAccess base sp conn clock s) (lease : Nat → Prop) : Prop where
  saves : ∀ i, i < 5 → WordIn lease (start.physical i)
  clockSlot : WordIn lease start.clockPhysical
  scratch : ScratchWrites base sp s lease

def TimerByteFrameExpected : Prop :=
  ∀ (base stack conn clock : Word) (cfg : Inputs) (s : RAMMachine)
    (stackLease : Nat → Prop),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ∀ admission : ExecutionAccess base stack conn clock cfg s,
    StackWrites admission.prologue stackLease →
    ∃ entered ready t, ∃ dispatch : DispatchAccess base (stack - 64) conn clock cfg entered,
      ∃ access : EpilogueAccess base conn (stack - 64) (choose cfg) ready,
        Fetched base s (entryTrace base (stack - 64)) entered ∧
        DispatchFetched base (stack - 64) conn clock cfg entered ready dispatch ∧
        Fetched base ready (finishTrace base conn (stack - 64)) t ∧
        MemoryFrame stackLease s ready ∧
        MemoryFrame (fun i => stackLease i ∨ ∃ j, j < 8 ∧
          i = (access.physical + BitVec.ofNat 64 j).toNat) s t ∧
        ∀ i, i < 8 → t.mem[(access.physical + BitVec.ofNat 64 i).toNat]? =
          some (((reference cfg).2 >>> (8 * i)).setWidth 8)

end Quic.SetLossTimer.RFC9002.RISCV64

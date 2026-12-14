import Expected.QuicSetLossTimerRFCRISCV64Observed

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

structure PhysicalAccess {base stack conn clock : Word} {cfg : Inputs} {s : RAMMachine}
    (entry : ABIExecutionAccess base stack conn clock cfg s) (out : Word) (stackLease : Nat → Prop) : Prop where
  scratch : StackWrites entry.prologue stackLease
  timer : ∀ {entered ready} {dispatch : DispatchAccess base (stack - 64) conn clock cfg entered},
    Fetched base s (entryTrace base (stack - 64)) entered →
    DispatchFetched base (stack - 64) conn clock cfg entered ready dispatch →
    ∀ access : EpilogueAccess base conn (stack - 64) (choose cfg) ready, access.physical = out
  independent : ∀ i, i < 8 → ¬stackLease (ByteAddress out i)

def TimerTransactionExpected : Prop :=
  ∀ (base stack conn clock out : Word) (cfg : Inputs) (s : RAMMachine),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ∀ entry : ABIExecutionAccess base stack conn clock cfg s,
    ∀ (lease : MemoryLease (stack - 64) conn clock) (stackLease : Nat → Prop),
    PhysicalAccess entry out stackLease →
    ∃ (events : List Quic.PTOPeriod.Event) (beforeCommit t : RAMMachine),
      LinkedFetched base s events t ∧ TimerSchedule base (stack - 64) conn clock cfg events ∧
      (∀ event ∈ events, BoundedEvent (stack - 64) conn clock event ∧ AccessWithin lease event) ∧
      t.regs.get? .PC = s.regs.get? .x1 ∧ t.regs.get? .x2 = some stack ∧
      t.regs.get? .x10 = some (reference cfg).1 ∧
      (∀ i : Fin 5, readSavedRegister t i = readSavedRegister s i) ∧
      MemoryFrame stackLease s beforeCommit ∧
      t.mem = (patchWord beforeCommit out (reference cfg).2).mem ∧
      MemoryFrame (fun i => stackLease i ∨ ∃ byte, byte < 8 ∧ i = ByteAddress out byte) s t ∧
      (∀ i, i < 8 →
        beforeCommit.mem[ByteAddress out i]? = s.mem[ByteAddress out i]? ∧
        t.mem[ByteAddress out i]? = some (((reference cfg).2 >>> (8 * i)).setWidth 8))

end Quic.SetLossTimer.RFC9002.RISCV64

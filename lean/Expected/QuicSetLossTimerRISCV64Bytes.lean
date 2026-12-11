import Expected.QuicSetLossTimerRISCV64Execution

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def WordIn (lease : Nat → Prop) (address : Word) : Prop :=
  ∀ i, i < 8 → lease (address + BitVec.ofNat 64 i).toNat

def MemoryFrame (lease : Nat → Prop) (s t : RAMMachine) : Prop :=
  ∀ index, ¬lease index → t.mem[index]? = s.mem[index]?

structure StackWrites (sp : Word) (stackLease : Nat → Prop) : Prop where
  ordinary : ∀ (s : RAMMachine) (address physical : Word),
    address ∈ [sp, sp + 8, sp + 16, sp + 24, sp + 32, sp + 40, sp + 48, sp + 56] →
    OrdinaryWordWrite s address physical → WordIn stackLease physical

def TimerByteFrameExpected : Prop :=
  ∀ (base stack conn clock : Word) (r : Recovery) (s : RAMMachine)
    (stackLease : Nat → Prop),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ExecutionAccess base stack conn clock r s →
    StackWrites (stack - 64) stackLease →
    ∃ entered ready t, ∃ dispatch : DispatchAccess base (stack - 64) conn clock r entered,
      ∃ access : EpilogueAccess base conn (stack - 64) (choose r) ready,
        Fetched base s (entryTrace base (stack - 64)) entered ∧
        DispatchFetched base (stack - 64) conn clock r entered ready dispatch ∧
        Fetched base ready (finishTrace base conn (stack - 64)) t ∧
        MemoryFrame stackLease s ready ∧
        MemoryFrame (fun i => stackLease i ∨ ∃ j, j < 8 ∧
          i = (access.physical + BitVec.ofNat 64 j).toNat) s t ∧
        ∀ i, i < 8 → t.mem[(access.physical + BitVec.ofNat 64 i).toNat]? =
          some (((reference r).2 >>> (8 * i)).setWidth 8)

end Quic.SetLossTimer.RISCV64

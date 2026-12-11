import Expected.QuicSetLossTimerRISCV64Bytes

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word)

def readSavedRegister (s : RAMMachine) (i : Fin 5) : Option Word :=
  match i with
  | 0 => s.regs.get? .x1
  | 1 => s.regs.get? .x18
  | 2 => s.regs.get? .x19
  | 3 => s.regs.get? .x20
  | _ => s.regs.get? .x9

def ByteAddress (p : Word) (i : Nat) : Nat := (p + BitVec.ofNat 64 i).toNat

def DisjointWords (a b : Word) : Prop :=
  ∀ i j, i < 8 → j < 8 → ByteAddress a i ≠ ByteAddress b j

structure SavedLayout (sp : Word) (physical : Nat → Word) (clockPhysical : Word) where
  scratch : Nat → Prop
  stores : ∀ (s : RAMMachine) (address p : Word), address ∈ [sp + 48, sp + 56] →
    OrdinaryWordWrite s address p → WordIn scratch p
  distinct : ∀ (i j : Fin 5), i ≠ j → DisjointWords (physical i) (physical j)
  separateClock : ∀ i : Fin 5, DisjointWords (physical i) clockPhysical
  separateScratch : ∀ (i : Fin 5) j, j < 8 → ¬scratch (ByteAddress (physical i) j)

structure ReturnReadback (base conn sp value : Word) (s : RAMMachine)
    (physical : Nat → Word) (access : EpilogueAccess base conn sp value s) : Prop where
  separateOutput : ∀ i : Fin 5, DisjointWords (physical i) access.physical
  mapping : ∀ (i : Fin 5) j, j < 8 →
    (patchWord s access.physical value).mem[ByteAddress (physical i) j]? =
      some (access.mapping.byteAt (stackSlot sp i + BitVec.ofNat 64 j))

structure ABIExecutionAccess (base stack conn clock : Word) (r : Recovery) (s : RAMMachine) where
  prologue : EntryAccess base (stack - 64) conn clock s
  initialized : ∀ i : Fin 5, ∃ v, readSavedRegister s i = some v
  layout : SavedLayout (stack - 64) prologue.physical prologue.clockPhysical
  body : ∀ entered, Fetched base s (entryTrace base (stack - 64)) entered →
    Nonempty (DispatchAccess base (stack - 64) conn clock r entered)
  finish : ∀ entered ready (dispatch : DispatchAccess base (stack - 64) conn clock r entered),
    Fetched base s (entryTrace base (stack - 64)) entered →
    DispatchFetched base (stack - 64) conn clock r entered ready dispatch →
    ∃ access : EpilogueAccess base conn (stack - 64) (choose r) ready,
      ReturnReadback base conn (stack - 64) (choose r) ready prologue.physical access

def TimerABIExpected : Prop :=
  ∀ (base stack conn clock : Word) (r : Recovery) (s : RAMMachine),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ABIExecutionAccess base stack conn clock r s →
    ∃ entered ready t, ∃ dispatch : DispatchAccess base (stack - 64) conn clock r entered,
      ∃ access : EpilogueAccess base conn (stack - 64) (choose r) ready,
      Fetched base s (entryTrace base (stack - 64)) entered ∧
      DispatchFetched base (stack - 64) conn clock r entered ready dispatch ∧
      Fetched base ready (finishTrace base conn (stack - 64)) t ∧
      t.regs.get? .PC = s.regs.get? .x1 ∧ t.regs.get? .x2 = some stack ∧
      t.regs.get? .x10 = some (reference r).1 ∧
      (∀ i : Fin 5, readSavedRegister t i = readSavedRegister s i) ∧
      t.mem = (patchWord ready access.physical (reference r).2).mem

end Quic.SetLossTimer.RISCV64

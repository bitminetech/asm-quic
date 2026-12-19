import Reference.QuicRangesAdd
import Expected.QuicOnLossTimerTimerImage
import Expected.QuicSetLossTimerRFCRISCV64Baseline
import Expected.QuicOnLossTimerRISCV64Platform
import Expected.QuicSpaceRV

noncomputable section

namespace Quic.OnLossTimer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered


open Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002.RISCV64 (ABIExecutionAccess PhysicalAccess readSavedRegister)

/-- The runtime supplies physical mappings, instruction access and stable
    storage at the actual nested entry, for every resident state satisfying
    the timer calling convention. -/
def TimerPlatform {k : ArmSite} (a : Invocation) (u : TimerPlacement a.calls k) :=
  let sp := a.b.childSP .linuxRV
  let conn := a.b.connection
  let clock := a.b.state + 208
  ∀ s : RAMMachine, PlatformFrame a s →
    s.regs.get? .PC = some u.load.base → s.regs.get? .x2 = some sp →
    s.regs.get? .x1 = some u.load.ret →
    s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    (∀ i : Fin 5, ∃ v, readSavedRegister s i = some v) →
    let cfg := SetLossTimer.RFC9002.inputsAt (fun v => mappedBytes (mapping a s) v 8) conn clock
    ∃ access : ABIExecutionAccess u.load.base sp conn clock cfg s,
      PhysicalAccess access (a.physical (conn + SetLossTimer.lossTimerOffset))
        (fun i => ∃ j < 64, i = (a.physical (sp - 64 + BitVec.ofNat 64 j)).toNat)

structure TimerEnv {k : ArmSite} (a : Invocation) (u : TimerPlacement a.calls k) : Prop where
  image : TimerImage a.b u (mappedRead a.physical a.initial) ((fun _ => True))
  backed : ∀ v, a.b.arena.Contains v → (a.initial.mem[(a.physical v).toNat]?).isSome
  platform : TimerPlatform a u

end Quic.OnLossTimer.RISCV64

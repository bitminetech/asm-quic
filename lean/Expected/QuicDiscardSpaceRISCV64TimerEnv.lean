import Reference.QuicRangesAdd
import Expected.QuicDiscardSpaceTimerImage
import Expected.QuicSetLossTimerRFCRISCV64Baseline
import Expected.QuicDiscardSpaceRISCV64Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceRV

noncomputable section

namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered


open Quic.RISCV64.WordRAM
open Quic.SetLossTimer.RFC9002.RISCV64 (ABIExecutionAccess PhysicalAccess readSavedRegister)

def timerConnection (a : Invocation) :=
  (buffers a).state + RangesAdd.readWord (mappedBytesView a.physical a.initial) (buffers a).request.toNat

/-- The runtime supplies physical mappings, instruction access and stable
    storage at the actual nested entry, for every resident state satisfying
    the timer calling convention. -/
def TimerPlatform {l : Load .linuxRV} {d : Children l} (a : Invocation) (u : TimerPlacement d) :=
  let sp := (buffers a).childSP .linuxRV
  let conn := timerConnection a
  let clock := (buffers a).state + 208
  ∀ s : RAMMachine, CallFrame a s →
    s.regs.get? .PC = some u.load.base → s.regs.get? .x2 = some sp →
    s.regs.get? .x1 = some u.load.ret →
    s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    (∀ i : Fin 5, ∃ v, readSavedRegister s i = some v) →
    let cfg := SetLossTimer.RFC9002.inputsAt (fun v => mappedBytes (mapping a s) v 8) conn clock
    ∃ access : ABIExecutionAccess u.load.base sp conn clock cfg s,
      PhysicalAccess access (a.physical (conn + SetLossTimer.lossTimerOffset))
        (fun i => ∃ j < 64, i = (a.physical (sp - 64 + BitVec.ofNat 64 j)).toNat)

structure TimerEnv {l : Load .linuxRV} {d : Children l} (a : Invocation) (u : TimerPlacement d) : Prop where
  image : TimerImage (buffers a) u (mappedRead a.physical a.initial) ((fun _ => True))
  backed : ∀ v, (buffers a).ram.Contains v → (a.initial.mem[(a.physical v).toNat]?).isSome
  platform : TimerPlatform a u

end Quic.DiscardSpace.Machine.RISCV64

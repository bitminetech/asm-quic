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

abbrev TimerEvent := PTOPeriod.Event

/-- Run the linked timer up to the first return to this call site. -/
def timerRaw {l : Load .linuxRV} (d : Children l) (s t : RAMMachine) : Prop :=
  SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.RISCV64.advance (d.load .timer).actualEntry) (fun v => v.regs.get? .PC = some (continuation (d.load .timer))) s t

def TimerRun {l : Load .linuxRV} (d : Children l) (s : RAMMachine) (es : List TimerEvent) (t : RAMMachine) : Prop :=
  timerRaw d s t ∧ SetLossTimer.RFC9002.RISCV64.LinkedFetched (d.load .timer).actualEntry s es t

end Quic.DiscardSpace.Machine.RISCV64

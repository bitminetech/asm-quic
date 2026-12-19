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

abbrev TimerEvent := PTOPeriod.Event

/-- Run the linked timer up to the first return to this call site. -/
def timerRaw (base ret : Address) (s t : RAMMachine) : Prop :=
  SetLossTimer.RFC9002.First (SetLossTimer.RFC9002.RISCV64.advance base) (fun v => v.regs.get? .PC = some ret) s t

def TimerRun (base ret : Address) (s : RAMMachine) (es : List TimerEvent) (t : RAMMachine) : Prop :=
  timerRaw base ret s t ∧ SetLossTimer.RFC9002.RISCV64.LinkedFetched base s es t

def timerLink (s : RAMMachine) (ret : Address) : Prop :=
  s.regs.get? .x1 = some ret

end Quic.OnLossTimer.RISCV64

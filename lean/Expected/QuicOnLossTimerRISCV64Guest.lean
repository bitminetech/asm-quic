import Expected.QuicOnLossTimerRISCV64SpaceEnv
import Expected.QuicOnLossTimerRISCV64TidyEnv
import Expected.QuicOnLossTimerRISCV64PeriodEnv
import Expected.QuicOnLossTimerRISCV64UnackedEnv
import Expected.QuicOnLossTimerRISCV64DetectEnv
import Expected.QuicOnLossTimerRISCV64TimerEnv
import Expected.QuicOnLossTimerOutcome
import Expected.QuicOnLossTimerRISCV64ABI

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

structure Environment (a : Invocation) where
  space : SpaceEnv a
  detect : DetectEnv a
  tidy : TidyEnv a
  period : PeriodEnv a
  unacked : UnackedEnv a
  loss : TimerPlacement a.calls .loss
  probe : TimerPlacement a.calls .probe
  lossImage : TimerEnv a loss
  probeImage : TimerEnv a probe

structure Guest where
  call : Invocation
  env : Environment call
  job : Work

def Admitted (l : Load .linuxRV) (g : Guest) :=
  Loaded l g.call ∧ Available .linuxRV g.call.b (mappedBytesView g.call.physical g.call.initial) g.job

end Quic.OnLossTimer.RISCV64

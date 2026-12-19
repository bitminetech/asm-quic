import Expected.QuicOnLossTimerARM64SpaceEnv
import Expected.QuicOnLossTimerARM64TidyEnv
import Expected.QuicOnLossTimerARM64PeriodEnv
import Expected.QuicOnLossTimerARM64UnackedEnv
import Expected.QuicOnLossTimerARM64DetectEnv
import Expected.QuicOnLossTimerARM64TimerEnv
import Expected.QuicOnLossTimerOutcome
import Expected.QuicOnLossTimerARM64ABI

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

structure Environment (a : Invocation os) where
  space : SpaceEnv a
  detect : DetectEnv a
  tidy : TidyEnv a
  period : PeriodEnv a
  unacked : UnackedEnv a
  loss : TimerPlacement a.calls .loss
  probe : TimerPlacement a.calls .probe
  lossImage : TimerEnv a loss
  probeImage : TimerEnv a probe

structure Guest (os : OS) where
  call : Invocation os
  env : Environment call
  job : Work

def Admitted {os : OS} (l : Load os.profile) (g : Guest os) :=
  Loaded l g.call ∧ Available os.profile g.call.b (bytes g.call.initial.mem) g.job

end Quic.OnLossTimer.ARM64

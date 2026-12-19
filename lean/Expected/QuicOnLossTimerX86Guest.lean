import Expected.QuicOnLossTimerX86SpaceEnv
import Expected.QuicOnLossTimerX86TidyEnv
import Expected.QuicOnLossTimerX86PeriodEnv
import Expected.QuicOnLossTimerX86UnackedEnv
import Expected.QuicOnLossTimerX86DetectEnv
import Expected.QuicOnLossTimerX86TimerEnv
import Expected.QuicOnLossTimerOutcome
import Expected.QuicOnLossTimerX86ABI

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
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
  timerEntry : canonical (a.b.child .timer) = true

structure Guest (os : OS) where
  call : Invocation os
  env : Environment call
  job : Work

def Admitted {os : OS} (l : Load os.profile) (g : Guest os) :=
  Loaded l g.call ∧ Available os.profile g.call.b (bytes g.call.initial.mem) g.job

end Quic.OnLossTimer.X86_64

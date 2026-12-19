import Expected.QuicOnLossTimerTimerImage
import Expected.QuicSetLossTimerRFCARM64Baseline
import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicSpaceARM64

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

structure TimerEnv {os : OS} {k : ArmSite} (a : Invocation os) (u : TimerPlacement a.calls k) : Prop where
  image : TimerImage a.b u a.initial.mem.read8 ((fun v => a.initial.mem.canExec v 1 = true))
  wrapper : readsImage a.initial.mem.read8 a.b.entry (fetchImage os.profile)
  timer : SetLossTimer.RFC9002.ARM64.HasImage u.load.base a.initial.mem
  space : Space.ARM64.HasImage (SetLossTimer.RFC9002.ARM64.spaceBase u.load.base) a.initial.mem
  period : PTOPeriodUncapped.ARM64.HasImage (SetLossTimer.RFC9002.ARM64.ptoBase u.load.base) a.initial.mem

end Quic.OnLossTimer.ARM64

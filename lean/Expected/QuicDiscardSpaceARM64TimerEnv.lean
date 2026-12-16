import Expected.QuicDiscardSpaceTimerImage
import Expected.QuicSetLossTimerRFCARM64Baseline
import Expected.QuicDiscardSpaceARM64Invocation
import Expected.QuicDiscardSpaceSites
import Expected.QuicSpaceARM64

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

structure TimerEnv {os : OS} {l : Load os.profile} {d : Children l} (a : Invocation os) (u : TimerPlacement d) : Prop where
  image : TimerImage (buffers a) u a.initial.mem.read8 ((fun v => a.initial.mem.canExec v 1 = true))
  wrapper : readsImage a.initial.mem.read8 (buffers a).entry (fetchImage os.profile)
  timer : SetLossTimer.RFC9002.ARM64.HasImage u.load.base a.initial.mem
  space : Space.ARM64.HasImage (SetLossTimer.RFC9002.ARM64.spaceBase u.load.base) a.initial.mem
  period : PTOPeriodUncapped.ARM64.HasImage (SetLossTimer.RFC9002.ARM64.ptoBase u.load.base) a.initial.mem

end Quic.DiscardSpace.Machine.ARM64

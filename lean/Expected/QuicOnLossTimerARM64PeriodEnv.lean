import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicPTOPeriodUncappedARM64Baseline
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def periodOS : OS → PTOPeriodUncapped.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def periodCode (b : Buffers) : Region := ⟨b.child .period,4 * PTOPeriodUncapped.ARM64.words.length⟩

structure PeriodEnv {os : OS} (a : Invocation os) : Prop where
  valid : (periodCode a.b).Valid
  state : a.b.arena.Disjoint (periodCode a.b)
  stack : (a.b.stack os.profile).Disjoint (periodCode a.b)
  separate : (a.b.code os.profile).Disjoint (periodCode a.b)
  image : ∀ m : Memory,
    (∀ v, (periodCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → PTOPeriodUncapped.ARM64.HasImage (a.b.child .period) m

end Quic.OnLossTimer.ARM64

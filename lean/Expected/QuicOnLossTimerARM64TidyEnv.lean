import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicRingTidyARM64Trace
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def tidyCode (b : Buffers) : Region := ⟨b.child .tidy,72⟩

structure TidyEnv {os : OS} (a : Invocation os) : Prop where
  valid : (tidyCode a.b).Valid
  state : a.b.arena.Disjoint (tidyCode a.b)
  stack : (a.b.stack os.profile).Disjoint (tidyCode a.b)
  separate : (a.b.code os.profile).Disjoint (tidyCode a.b)
  image : ∀ m : Memory,
    (∀ v, (tidyCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → RingTidy.ARM64.HasImage (a.b.child .tidy) m

end Quic.OnLossTimer.ARM64

import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicCryptoUnackedARM64Baseline
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def unackedOS : OS → CryptoUnacked.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def unackedCode (b : Buffers) : Region := ⟨b.child .unacked,CryptoUnacked.armImage.length⟩

structure UnackedEnv {os : OS} (a : Invocation os) : Prop where
  valid : (unackedCode a.b).Valid
  state : a.b.arena.Disjoint (unackedCode a.b)
  stack : (a.b.stack os.profile).Disjoint (unackedCode a.b)
  separate : (a.b.code os.profile).Disjoint (unackedCode a.b)
  image : ∀ m : Memory,
    (∀ v, (unackedCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → CryptoUnacked.ARM64.HasImage (a.b.child .unacked) m

end Quic.OnLossTimer.ARM64

import Expected.QuicOnLossTimerARM64SpaceRun
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def spaceCode (b : Buffers) : Region := ⟨b.child .space,28⟩

structure SpaceEnv {os : OS} (a : Invocation os) : Prop where
  valid : (spaceCode a.b).Valid
  state : a.b.arena.Disjoint (spaceCode a.b)
  stack : (a.b.stack os.profile).Disjoint (spaceCode a.b)
  separate : (a.b.code os.profile).Disjoint (spaceCode a.b)
  image : ∀ m : Memory,
    (∀ v, (spaceCode a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) → Space.ARM64.HasImage (a.b.child .space) m

end Quic.OnLossTimer.ARM64

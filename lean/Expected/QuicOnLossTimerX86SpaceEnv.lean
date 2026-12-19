import Expected.QuicOnLossTimerX86SpaceRun
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def spaceCode (b : Buffers) : Region := ⟨b.child .space,22⟩

structure SpaceEnv {os : OS} (a : Invocation os) : Prop where
  valid : (spaceCode a.b).Valid
  state : a.b.arena.Disjoint (spaceCode a.b)
  stack : (a.b.stack os.profile).Disjoint (spaceCode a.b)
  separate : (a.b.code os.profile).Disjoint (spaceCode a.b)
  image : ∀ m : Mem, (∀ v, (spaceCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    Space.X86_64.memoryImage (a.b.child .space) m = Space.Registered.image os.profile
  executable : ∀ v, (spaceCode a.b).Contains v → a.executable v ∧ canonical v = true

end Quic.OnLossTimer.X86_64

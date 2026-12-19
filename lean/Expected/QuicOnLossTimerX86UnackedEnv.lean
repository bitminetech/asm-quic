import Expected.QuicOnLossTimerX86Platform
import Expected.QuicCryptoUnackedX86_64Baseline
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def unackedOS : OS → CryptoUnacked.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def unackedCode (b : Buffers) : Region := ⟨b.child .unacked,CryptoUnacked.x86Image.length⟩

structure UnackedEnv {os : OS} (a : Invocation os) : Prop where
  valid : (unackedCode a.b).Valid
  state : a.b.arena.Disjoint (unackedCode a.b)
  stack : (a.b.stack os.profile).Disjoint (unackedCode a.b)
  separate : (a.b.code os.profile).Disjoint (unackedCode a.b)
  image : ∀ m : Mem, (∀ v, (unackedCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    CryptoUnacked.X86_64.HasImage (a.b.child .unacked) m
  executable : ∀ v, (unackedCode a.b).Contains v → a.executable v ∧ canonical v = true

end Quic.OnLossTimer.X86_64

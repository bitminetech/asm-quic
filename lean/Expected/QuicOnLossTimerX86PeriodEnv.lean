import Expected.QuicOnLossTimerX86Platform
import Expected.QuicPTOPeriodUncappedX86_64Baseline
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def periodOS : OS → PTOPeriodUncapped.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def periodCode (b : Buffers) : Region := ⟨b.child .period,PTOPeriodUncapped.X86_64.byteImage.length⟩

structure PeriodEnv {os : OS} (a : Invocation os) : Prop where
  valid : (periodCode a.b).Valid
  state : a.b.arena.Disjoint (periodCode a.b)
  stack : (a.b.stack os.profile).Disjoint (periodCode a.b)
  separate : (a.b.code os.profile).Disjoint (periodCode a.b)
  image : ∀ m : Mem, (∀ v, (periodCode a.b).Contains v → m.read v = a.initial.mem.read v) →
    PTOPeriodUncapped.X86_64.memoryImage (a.b.child .period) m = PTOPeriodUncapped.X86_64.byteImage
  executable : ∀ v, (periodCode a.b).Contains v → a.executable v ∧ canonical v = true

end Quic.OnLossTimer.X86_64

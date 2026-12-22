import Expected.QuicOnAckTiming
import Expected.QuicOnAckX86GrowthStop
import Expected.QuicOnAckX86ThroughSample

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def growthText (b : Buffers) : Region := ⟨b.child .growth,108⟩

structure GrowthImage {os : OS} (a : Invocation os) : Prop where
  valid : (growthText a.b).Valid
  fixed : ∀ v, (growthText a.b).Contains v → untouched os.profile a.b v
  gate : Quic.StreamFree.Registered.readsImage a.initial.mem.read (a.b.child .growth) CCAckedRFC.X86_64.gate
  body : Quic.StreamFree.Registered.readsImage a.initial.mem.read (CCAckedRFC.X86_64.bodyBase (a.b.child .growth)) CCAcked.X86_64.bytes
  executable : ∀ v, (growthText a.b).Contains v → a.executable v ∧ canonical v = true

def growthOS : OS → CCAckedRFC.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def growthLoad {os : OS} (l : Load os.profile) : Load (growthOS os).profile := by
  cases os <;> exact l

open Quic.StreamFree.Registered (readsImage)
end Quic.OnAck.X86_64

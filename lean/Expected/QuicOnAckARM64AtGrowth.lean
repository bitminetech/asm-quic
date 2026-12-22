import Expected.QuicOnAckARM64GrowthStop
import Expected.QuicOnAckARM64ThroughSample
import Expected.QuicOnAckTiming

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def growthText (b : Buffers) : Region := ⟨b.child .growth,148⟩

structure GrowthImage {os : OS} (a : Invocation os) : Prop where
  valid : (growthText a.b).Valid
  fixed : ∀ v, (growthText a.b).Contains v → untouched os.profile a.b v
  gate : ∀ i : Fin CCAckedRFC.ARM64.gate.length,
    let v := CCAcked.relativeAddress (a.b.child .growth) (4*i.val)
    v.toNat % 4 = 0 ∧ a.initial.mem.canExec v 4 = true ∧
      a.initial.mem.read32 v = CCAckedRFC.ARM64.gate[i.val]
  body : CCAcked.ARM64.HasImage (CCAckedRFC.ARM64.bodyBase (a.b.child .growth)) a.initial.mem

def growthOS : OS → CCAckedRFC.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def growthLoad {os : OS} (l : Load os.profile) : Load (growthOS os).profile := by
  cases os <;> exact l

end Quic.OnAck.ARM64

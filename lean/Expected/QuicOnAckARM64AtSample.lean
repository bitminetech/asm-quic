import Expected.QuicOnAckARM64SampleStop
import Expected.QuicOnAckARM64SentTrace
import Expected.QuicOnAckMarked
import Expected.QuicOnAckSampleLink
import Expected.QuicOnAckSentStorage

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def sampleText (b : Buffers) : Region := ⟨b.child .rtt,188⟩

structure SampleImage {os : OS} (a : Invocation os) : Prop where
  valid : (sampleText a.b).Valid
  fixed : ∀ v, (sampleText a.b).Contains v → untouched os.profile a.b v
  child : RTTSample.ARM64.HasImage (a.b.child .rtt) a.initial.mem

def sampleOS : OS → RTTSample.ARM64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def sampleLoad {os : OS} (l : Load os.profile) : Load (sampleOS os).profile := by
  cases os <;> exact l

end Quic.OnAck.ARM64

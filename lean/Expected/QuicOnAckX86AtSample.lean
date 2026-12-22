import Expected.QuicOnAckMarked
import Expected.QuicOnAckSampleLink
import Expected.QuicOnAckSentStorage
import Expected.QuicOnAckX86SampleStop
import Expected.QuicOnAckX86SentTrace

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

def sampleText (b : Buffers) : Region := ⟨b.child .rtt,239⟩

structure SampleImage {os : OS} (a : Invocation os) : Prop where
  valid : (sampleText a.b).Valid
  fixed : ∀ v, (sampleText a.b).Contains v → untouched os.profile a.b v
  child : Quic.StreamFree.Registered.readsImage a.initial.mem.read (a.b.child .rtt) (RTTSample.X86_64.bytes)
  executable : ∀ v, (sampleText a.b).Contains v → a.executable v ∧ canonical v = true

def sampleOS : OS → RTTSample.X86_64.OS
  | .linux => .linux
  | .macos => .macos
  | .windows => .windows

def sampleLoad {os : OS} (l : Load os.profile) : Load (sampleOS os).profile := by
  cases os <;> exact l

open Quic.StreamFree.Registered (readsImage)
end Quic.OnAck.X86_64

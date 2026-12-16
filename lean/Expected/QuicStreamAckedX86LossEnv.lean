import Expected.QuicStreamAckedX86Insert
import Expected.QuicStreamAckedRecovery
import Expected.QuicStreamLostX86_64


namespace Quic.StreamAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

def lossOffset (a : Invocation os) := (request (bytes a.initial.mem) (buffers a)).stream

def lossBuffers (a : Invocation os) := lossLayout (buffers a) os.profile (lossOffset a)

def platform : OS → StreamLoss.X86_64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

structure LossEnv (a : Invocation os) (d : Children l) : Prop where
  image : StreamLoss.Registered.Holds (bytes a.initial.mem) ((lossBuffers a).code os.profile)
    (StreamLost.Linked.text os.profile)
  body : StreamLoss.X86_64.Image (lossBuffers a).entry a.initial.mem
  executable : ∀ v, ((lossBuffers a).code os.profile).Contains v →
    a.executable v ∧ canonical v = true

end Quic.StreamAcked.X86_64

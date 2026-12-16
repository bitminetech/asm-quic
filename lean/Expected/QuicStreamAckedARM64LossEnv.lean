import Expected.QuicStreamAckedARM64Insert
import Expected.QuicStreamAckedRecovery
import Expected.QuicStreamLostARM64


namespace Quic.StreamAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

def lossOffset (a : Invocation os) := (request (bytes a.initial.mem) (buffers a)).stream

def lossBuffers (a : Invocation os) := lossLayout (buffers a) os.profile (lossOffset a)

def platform : OS → StreamLoss.ARM64.OS
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

structure LossEnv (a : Invocation os) (d : Children l) : Prop where
  image : StreamLoss.Registered.Holds (bytes a.initial.mem) ((lossBuffers a).code os.profile)
    (StreamLost.Linked.text os.profile)
  body : StreamLoss.ARM64.HasImage (lossBuffers a).entry a.initial.mem

end Quic.StreamAcked.ARM64

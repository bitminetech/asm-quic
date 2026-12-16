import Expected.QuicStreamAckedARM64LossEnv
namespace Quic.StreamAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

abbrev RetryEvent := StreamLoss.ARM64.Event

structure LossRun (a : Invocation os) (recov : Recovery d (buffers a) (lossOffset a))
    (s : State) (call : StreamLoss.ARM64.Call (platform os)) (es : List RetryEvent) (t : State) : Prop where
  entry : call.s = s
  layout : call.d.b = lossBuffers a
  incoming : call.d.e = lossSite os.profile
  load : HEq call.d.load (d.load .retry)
  nested : HEq call.d.childLoad recov.nested
  execution : StreamLoss.Registered.Witness (StreamLoss.ARM64.model (platform os)) call t es

end Quic.StreamAcked.ARM64

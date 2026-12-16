import Expected.QuicStreamAckedX86LossEnv
namespace Quic.StreamAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

abbrev RetryEvent := StreamLoss.X86_64.Event

structure LossRun (a : Invocation os) (recov : Recovery d (buffers a) (lossOffset a))
    (s : Cpu) (call : StreamLoss.X86_64.Call (platform os)) (es : List RetryEvent) (t : Cpu) : Prop where
  entry : call.s = s
  layout : call.d.b = lossBuffers a
  incoming : call.d.e = lossSite os.profile
  load : HEq call.d.load (d.load .retry)
  nested : HEq call.d.childLoad recov.nested
  execution : StreamLoss.Registered.Witness (StreamLoss.X86_64.model (platform os)) call t es

end Quic.StreamAcked.X86_64

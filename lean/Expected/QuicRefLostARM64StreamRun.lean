import Expected.QuicRefLostARM64StreamEnv
namespace Quic.RefLost.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered



open Quic.SetLossTimer.RFC9002 (First)

variable {os : OS} {l : Load os.profile} {d : Children l}

def streamRaw (z : LossLink d) (p : Buffers) (v : Address) (s t : State) : Prop :=
  let b := streamBuffers z p v
  First StreamLoss.ARM64.advance (fun u => u.pc = b.ret) s t

def StreamRun (a : Invocation os) (z : LossLink d) (v : Address)
    (s : State) (es : List StreamLoss.ARM64.Event) (t : State) : Prop :=
  ∃ c : StreamLoss.ARM64.Call (lossOS os), c.s = s ∧
    c.d.b = streamBuffers z (buffers a) v ∧
    StreamLoss.Registered.Witness (StreamLoss.ARM64.model (lossOS os)) c t es

end Quic.RefLost.ARM64

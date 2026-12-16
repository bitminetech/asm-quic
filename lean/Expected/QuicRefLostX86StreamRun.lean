import Expected.QuicRefLostX86StreamEnv
namespace Quic.RefLost.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered



open Quic.SetLossTimer.RFC9002 (First)

variable {os : OS} {l : Load os.profile} {d : Children l}

def streamRaw (z : LossLink d) (p : Buffers) (v : Address) (s t : Cpu) : Prop :=
  let b := streamBuffers z p v
  First (StreamLoss.X86_64.advance b) (fun u => u.rip = b.ret) s t

def StreamRun (a : Invocation os) (z : LossLink d) (v : Address)
    (s : Cpu) (es : List StreamLoss.X86_64.Event) (t : Cpu) : Prop :=
  ∃ c : StreamLoss.X86_64.Call (lossOS os), c.s = s ∧
    c.d.b = streamBuffers z (buffers a) v ∧
    StreamLoss.Registered.Witness (StreamLoss.X86_64.model (lossOS os)) c t es

end Quic.RefLost.X86_64

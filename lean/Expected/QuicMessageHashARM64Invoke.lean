import Expected.QuicMessageHashARM64Entry
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}

open Crypto.ARM64.Imported (InstructionObservation)
open Quic.TlsHash.ARM64.Native

def RunTo (base delta : Addr) (s out : State) (pre : List Observation)
    (body : List InstructionObservation) (post : List Observation) : Prop :=
  ∃ t, out = restoreFull base t ∧ ObservedReplay (Quic.TlsHash.ARM64.program base) s pre (entry base delta s) ∧ pre.length = 10 ∧
    Confined (target base delta) (entry base delta s) body ∧
    Fetched (target base delta) (entry base delta s) body t ∧
    Crypto.ARM64.Imported.runToReturn (Crypto.ARM64.Imported.program (target base delta))
      (budget (countAt s)) (entry base delta s) = some t ∧ body.length ≤ budget (countAt s) ∧
    ObservedReplay (Quic.TlsHash.ARM64.program base) t post (restoreFull base t) ∧ post.length = 7 ∧
    CallerOutcome base delta (fun a b => a = entry base delta s ∧ b = t) s

end Quic.MessageHash.ARM64

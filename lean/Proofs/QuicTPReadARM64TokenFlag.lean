import Proofs.QuicTPReadARM64PublishToken

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}



theorem singleRun (e : Loaded l a) (z : DecoderGrant a) (g : CIDGrant a) :
    ∃ (log : List (Observation Trace)) (status : Nat) (t : Arm64.State),
      Complete a log status t ∧ cost charge log ≤ 240 * (incomingWire a.b (bytes a.initial.mem)).length + 512 ∧
      (status,state (view (bytes t.mem) a.b.connection)) =
        reference (peerContext a) (state (view (bytes a.initial.mem) a.b.connection))
          (incomingWire a.b (bytes a.initial.mem)) := by
  obtain ⟨log,status,t,_,done,_,bound⟩ := pairedRuns e e z z g g rfl
    ⟨rfl,rfl,rfl,rfl,rfl⟩ (.refl _ _)
  refine ⟨log,status,t,done,bound,Prod.ext done.exactBytes.1 ?_⟩
  exact (prefix_state done.exactBytes.2).trans (realizes _ _)

end Quic.TPRead.ARM64

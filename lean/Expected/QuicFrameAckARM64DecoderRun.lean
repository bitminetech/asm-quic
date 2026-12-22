import Expected.QuicFrameAckARM64DecoderGrant
import Expected.QuicV3ARM64State
import Expected.QuicV3ARM64Targets
import Requirements.QuicVgetARM64

namespace Quic.FrameAck.ARM64

open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

open Quic.Slot.Registered (Obs)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State} {j : TripleSite} {i : Nat}

def decoderRun (a : Invocation os) (s t : Arm64.State) :=
  SetLossTimer.RFC9002.First (V3.ARM64.advance (a.b.child .triple)) (fun t => t.pc = reg s 30) s t

def decoderWitness (a : Invocation os) (s t : Arm64.State) (es : List Obs) :=
  ∃ (j : TripleSite) (i : Nat) (k : V3.ARM64.Call (decoderOS os)),
    k.s = s ∧ k.d.a = j.args os.profile a.b i ∧
    k.d.l = ((decoderOS_eq os) ▸ a.calls (j.call.index os.profile)) ∧
    V3.Witness (V3.ARM64.model (decoderOS os)) k t es

def decoderChildren (a : Invocation os) (rest : Children Arm64.State) : Children Arm64.State where
  Log := Sum (List Obs) rest.Log
  run c s t := match c with
    | .triple => decoderRun a s t
    | _ => rest.run c s t
  witness c s t e := match c,e with
    | .triple,.inl es => decoderWitness a s t es
    | .triple,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness c s t es

def decoderTrace (a : Invocation os) (j : TripleSite) (i : Nat) (wire : Wire) :=
  V3.trace V3.ARM64.blocks (j.args os.profile a.b i) (tags 3 wire)

end Quic.FrameAck.ARM64

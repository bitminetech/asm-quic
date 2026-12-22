import Expected.QuicFrameAckX86DecoderGrant
import Expected.QuicV3X86_64Targets

namespace Quic.FrameAck.X86_64

open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load)
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

open Quic.Slot.Registered (Obs)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {j : TripleSite} {i : Nat}

def decoderRun (a : Invocation os) (s t : Cpu) :=
  SetLossTimer.RFC9002.First (V3.X86_64.advance (a.b.child .triple)) (fun t => t.rip = s.mem.readSize .q s.regs.rsp) s t

def decoderWitness (a : Invocation os) (s t : Cpu) (es : List Obs) :=
  ∃ (j : TripleSite) (i : Nat) (k : V3.X86_64.Call (decoderOS os)),
    k.s = s ∧ k.d.a = j.args os.profile a.b i ∧
    k.d.l = ((decoderOS_eq os) ▸ a.calls (j.call.index os.profile)) ∧
    V3.Witness (V3.X86_64.model (decoderOS os)) k t es

def decoderChildren (a : Invocation os) (rest : Children Cpu) : Children Cpu where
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
  V3.trace V3.X86_64.blocks (j.args os.profile a.b i) (tags 3 wire)

end Quic.FrameAck.X86_64

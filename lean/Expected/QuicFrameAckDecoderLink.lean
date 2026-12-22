import Expected.QuicFrameAckBranch
import Expected.QuicFrameAckRegions
import Expected.QuicFrameAckWork
import Expected.QuicV3Baseline

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.Put24.Contract (Load)
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

inductive TripleSite where
  | header
  | ecn
  deriving DecidableEq

def tripleCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .triple,(V3.Linked.text p).length⟩

structure TripleCode (p : Profile) (b : Buffers) : Prop where
  valid : (tripleCode p b).Valid
  apart : (b.code p).Disjoint (tripleCode p b)
  fixed : ∀ x, (tripleCode p b).Contains x → untouched p b x

namespace TripleSite

def call : TripleSite → Call
  | .header => .header
  | .ecn => .ecn

def args (j : TripleSite) (p : Profile) (b : Buffers) (i : Nat) : V3.Args where
  entry := b.child .triple
  ret := b.entry + BitVec.ofNat 64 (j.call.next p)
  sp := childSP p b
  packet := b.packet
  bounds := match j with
    | .header => b.request + 24
    | .ecn => scratchAt p b 0
  output := match j with
    | .header => workAt b 64
    | .ecn => scratchAt p b 16
  first := i
  stop := b.stop

variable (j : TripleSite) {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

end TripleSite
end Quic.FrameAck.Registered

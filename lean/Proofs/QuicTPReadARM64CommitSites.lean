import Proofs.QuicTPReadARM64Parsed
import Proofs.QuicTPReadTransmit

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


def publishTokenLog (p : Profile) (b : Buffers) (present : Bool) :=
  tokenBitLog b ++ (if present then sendTokenLog p b ++ flagLog b else [])

theorem publishToken (e : Loaded l a) (c : Children Arm64.State) (h : PublishAt a s 1152 m q 9) :
    ∃ t, Route engine os.profile a.b c
      ((publishTokenLog os.profile a.b q.token.isSome).map Observation.step) s t ∧
      CommitAt a t 1176 ∧ BeforeTx a.b (bytes a.initial.mem) (bytes t.mem) q := by
  obtain ⟨u,r0,h0⟩ := tokenBit e c h
  cases ok : q.token with
  | none =>
    rw [ok] at h0
    refine ⟨u,?_,h0.commitAt e,h0.mem.noToken ok⟩
    simpa [publishTokenLog] using r0
  | some v =>
    rw [ok] at h0
    obtain ⟨w,r1,h1,mid,lo,hi⟩ := sendToken e c h0
    obtain ⟨t,r2,h2,store⟩ := setFlag e c h1
    have flag := h0.mem.tokenPair e.geometry ok lo hi
    refine ⟨t,?_,h2,flag.finish e.geometry ok store⟩
    simp only [publishTokenLog,Option.isSome_some,if_true,List.map_append]
    exact r0.append (r1.append r2)

end Quic.TPRead.ARM64

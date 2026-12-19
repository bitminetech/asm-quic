import Proofs.QuicAckFrameARM64Enter

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {off : Nat}
open Quic.Put24.Contract (Profile)
def copyLog (p : Profile) (b : Buffers) (k : Fin 6) (off n : Nat) :=
  enterLog p b k ++ walkLog p b k off 0 n

theorem copy (e : Loaded l a) {base : State} (h : Encoded a k v (dest a.b off) base s)
    (fit : off + (Varint.encodeList v).length ≤ 1184) :
    ∃ t, Runs a (copyLog os.profile a.b k off (Varint.encodeList v).length) s t ∧
      Copied a k v off s t := by
  obtain ⟨u,r,p⟩ := enter e h fit
  obtain ⟨t,path,c⟩ := walk e _ p (Nat.zero_add _)
  exact ⟨t,r.append path,c⟩

end Quic.AckFrame.ARM64

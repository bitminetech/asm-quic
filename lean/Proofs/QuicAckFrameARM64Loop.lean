import Proofs.QuicAckFrameARM64Walk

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


variable {off i : Nat}
theorem walk (e : Loaded l a) (n : Nat) (h : Moving a k v off s t i)
    (rem : i+n = (Varint.encodeList v).length) :
    ∃ u, Runs a (walkLog os.profile a.b k off i n) t u ∧ Copied a k v off s u := by
  induction n generalizing i t with
  | zero =>
    rw [Nat.add_zero] at rem
    subst i
    exact finishMove h e
  | succ n ih =>
    obtain ⟨u,r,p⟩ := move e h (by omega)
    obtain ⟨w,d,c⟩ := ih p (by omega)
    exact ⟨w,by rw [walkLog];exact r.append d,c⟩

end Quic.AckFrame.ARM64

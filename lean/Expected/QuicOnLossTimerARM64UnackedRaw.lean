import Expected.QuicOnLossTimerARM64Platform
import Expected.QuicCryptoUnackedARM64Baseline
namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def unackedRaw (base ret : Address) (s t : State) : Prop :=
  ∃ es : List CryptoUnacked.Access, CryptoUnacked.ARM64.Executes base ret es s t

end Quic.OnLossTimer.ARM64

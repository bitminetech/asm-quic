import Expected.QuicOnLossTimerX86Platform
import Expected.QuicCryptoUnackedX86_64Baseline
namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnLossTimer.Registered

def unackedRaw (base ret : Address) (s t : Cpu) : Prop :=
  ∃ es : List CryptoUnacked.Access, CryptoUnacked.X86_64.Executes base ret es s t

end Quic.OnLossTimer.X86_64

import Expected.QuicOnStopSendingARM64Program
import Expected.QuicOnStopSendingExecution

namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStopSending.Registered

def engine : Engine State where
  pc s := some s.pc
  instruction base s e u :=
    Step (program base) s u ∧ e = observe base ((s.pc - base).toNat / 4) s

end Quic.OnStopSending.ARM64

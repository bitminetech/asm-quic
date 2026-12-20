import Expected.QuicOnClientHelloARM64Program
import Expected.QuicOnClientHelloExecution

namespace Quic.OnClientHello.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnClientHello.Registered

def engine : Engine Arm64.State where
  pc s := some s.pc
  instruction base s e u :=
    Step (program base) s u ∧ e = observe base ((s.pc - base).toNat / 4) s

end Quic.OnClientHello.ARM64

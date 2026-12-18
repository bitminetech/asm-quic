import Expected.QuicOnResetStreamX86Program
import Expected.QuicOnResetStreamExecution

namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnResetStream.Registered

def engine : Engine Cpu where
  pc s := some s.rip
  instruction base s e u :=
    s.ms = none ∧ ∃ i, fetch base (s.rip - base).toNat s = some i ∧
      e = observe s i ∧ u = step i s

end Quic.OnResetStream.X86_64

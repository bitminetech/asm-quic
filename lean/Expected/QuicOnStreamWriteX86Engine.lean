import Expected.QuicOnStreamWriteX86Program
import Expected.QuicOnStreamWriteExecution

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnStreamWrite.Registered

def engine : Engine Cpu where
  pc s := some s.rip
  instruction base s e u :=
    s.ms = none ∧ ∃ i, fetch base (s.rip - base).toNat s = some i ∧
      e = observe s i ∧ u = step i s

end Quic.OnStreamWrite.X86_64

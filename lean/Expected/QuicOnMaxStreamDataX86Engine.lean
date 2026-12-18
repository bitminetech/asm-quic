import Expected.QuicOnMaxStreamDataX86Program
import Expected.QuicOnMaxStreamDataExecution

namespace Quic.OnMaxStreamData.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.OnMaxStreamData.Registered

def engine : Engine Cpu where
  pc s := some s.rip
  instruction base s e u :=
    s.ms = none ∧ ∃ i, fetch base (s.rip - base).toNat s = some i ∧
      e = observe s i ∧ u = step i s

end Quic.OnMaxStreamData.X86_64

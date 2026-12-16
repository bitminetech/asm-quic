import Proofs.QuicHandshakeCompleteRISCV64Call
import Proofs.QuicHandshakeCompleteView
import Proofs.QuicHandshakeCompleteRISCV64First
import Proofs.QuicHandshakeCompleteGeometry

noncomputable section
namespace Quic.HandshakeComplete.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def Fixed (a : Invocation) (s : RAMMachine) : Prop :=
  CallFrame a s ∧
  HasWord s 25 (reg a.initial .x25) ∧
  HasWord s 26 (reg a.initial .x26) ∧
  HasWord s 27 (reg a.initial .x27)

structure Control (a : Invocation) (s : RAMMachine) : Prop where
  sp : HasWord s 2 (frame (buffers a))
  fixed : Fixed a s
  saved : Spills (buffers a) a.initial (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)

end Quic.HandshakeComplete.Machine.RISCV64

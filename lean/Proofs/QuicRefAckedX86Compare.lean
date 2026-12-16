import Proofs.QuicRefAckedX86Tag
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

theorem compare2 (v : UInt8) (f : Flags) :
    (Flags.sub .d (v.toBitVec.setWidth 64 &&& 0xffffffff) 2 f).zf =
      decide (v = 2) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare7 (v : UInt8) (f : Flags) :
    (Flags.sub .d (v.toBitVec.setWidth 64 &&& 0xffffffff) 7 f).zf =
      decide (v = 7) := by
  change (_ == 0) = _
  simp only [Flags.subResult,Value.trunc,Size.mask]
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

end Quic.RefAcked.X86_64

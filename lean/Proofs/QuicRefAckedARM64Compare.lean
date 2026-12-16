import Proofs.QuicRefAckedARM64Tag
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



theorem compare2 (v : UInt8) :
    ConditionHolds .EQ
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~2#32) true).2 =
      decide (v = 2) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare7 (v : UInt8) :
    ConditionHolds .NE
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~7#32) true).2 =
      decide (v ≠ 7) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

end Quic.RefAcked.ARM64

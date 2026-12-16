import Proofs.QuicRefLostARM64Tag
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



structure Testing (a : Invocation os) (s : State) (off : Nat) : Prop extends Gate a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  value : reg s 9 = (tag a).toBitVec.setWidth 64

theorem compare2 (v : UInt8) :
    ConditionHolds .EQ
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~2#32) true).2 =
      decide (v = 2) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare1 (v : UInt8) :
    ConditionHolds .NE
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~1#32) true).2 =
      decide (v ≠ 1) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare3 (v : UInt8) :
    ConditionHolds .EQ
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~3#32) true).2 =
      decide (v = 3) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare5 (v : UInt8) :
    ConditionHolds .EQ
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~5#32) true).2 =
      decide (v = 5) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare6 (v : UInt8) :
    ConditionHolds .EQ
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~6#32) true).2 =
      decide (v = 6) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare9 (v : UInt8) :
    ConditionHolds .NE
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~9#32) true).2 =
      decide (v ≠ 9) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare4 (v : UInt8) :
    ConditionHolds .EQ
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~4#32) true).2 =
      decide (v = 4) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare7 (v : UInt8) :
    ConditionHolds .EQ
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~7#32) true).2 =
      decide (v = 7) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

theorem compare8 (v : UInt8) :
    ConditionHolds .NE
      (AddWithCarry32 ((v.toBitVec.setWidth 64).setWidth 32) (~~~8#32) true).2 =
      decide (v ≠ 8) := by
  cases v with
  | ofBitVec a => cases a; decide +revert +kernel

end Quic.RefLost.ARM64

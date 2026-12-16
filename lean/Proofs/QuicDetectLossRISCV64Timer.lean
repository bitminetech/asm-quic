import Proofs.QuicDetectLossReset
import Proofs.QuicDetectLossRISCV64SpaceFound
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def spacePtr (a : Invocation) := connection a + spaceResult a
def clearView (a : Invocation) := cleared (arena a a.initial) a.input.c a.input.x
def largest (a : Invocation) := ackNumber (arena a a.initial) a.input.c a.input.x

theorem space_field (a : Invocation) (i : Nat) (fit : i+8 ≤ 496) (align : i%8 = 0) :
    Field (buffers a) (spacePtr a + BitVec.ofNat 64 i)
      (a.input.c + RecordGone.spaceOffset a.input.x.space + i) := by
  unfold spacePtr spaceResult
  rw [show (space a).toNat = a.input.x.space from a.input.space_nat]
  exact a.input.spaceField i fit align

theorem timer_field (a : Invocation) :
    Field (buffers a) (spacePtr a + 56) (timerOffset a.input.c a.input.x) :=
  space_field a 56 (by decide) (by decide)

theorem ack_field (a : Invocation) :
    Field (buffers a) (spacePtr a + 16) (ackOffset a.input.c a.input.x) :=
  space_field a 16 (by decide) (by decide)

structure Reset (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 68)
  base : HasWord s 25 ((buffers a).state)
  index : HasWord s 18 (space a)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  ptr : HasWord s 19 (spacePtr a)
  view : View (buffers a) (arena a s) (clearView a)

end Quic.DetectLoss.Machine.RISCV64

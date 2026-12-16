import Proofs.QuicDetectLossReset
import Proofs.QuicDetectLossARM64SpaceFound
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def spacePtr (a : Invocation os) := connection a + spaceResult a
def clearView (a : Invocation os) := cleared (arena a a.initial) a.input.c a.input.x
def largest (a : Invocation os) := ackNumber (arena a a.initial) a.input.c a.input.x

theorem space_field (a : Invocation os) (i : Nat) (fit : i+8 ≤ 496) (align : i%8 = 0) :
    Field (buffers a) (spacePtr a + BitVec.ofNat 64 i)
      (a.input.c + RecordGone.spaceOffset a.input.x.space + i) := by
  unfold spacePtr spaceResult
  rw [show (space a).toNat = a.input.x.space from a.input.space_nat]
  exact a.input.spaceField i fit align

theorem timer_field (a : Invocation os) :
    Field (buffers a) (spacePtr a + 56) (timerOffset a.input.c a.input.x) :=
  space_field a 56 (by decide) (by decide)

theorem ack_field (a : Invocation os) :
    Field (buffers a) (spacePtr a + 16) (ackOffset a.input.c a.input.x) :=
  space_field a 16 (by decide) (by decide)

structure Reset (a : Invocation os) (s : State) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + 92
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  ptr : reg s 21 = spacePtr a
  view : View (buffers a) (arena a s) (clearView a)

end Quic.DetectLoss.Machine.ARM64

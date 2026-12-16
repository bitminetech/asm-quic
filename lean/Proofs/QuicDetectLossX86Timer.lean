import Proofs.QuicDetectLossReset
import Proofs.QuicDetectLossX86SpaceFound
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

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

structure Reset (a : Invocation os) (s : Cpu) : Prop extends Control a s where
  pc : s.rip = addr (buffers a).entry 81
  base : s.regs.r15 = (buffers a).state
  index : s.regs.rbp = (space a)
  connPtr : s.regs.rbx = (connection a)
  ptr : s.regs.r12 = spacePtr a
  view : View (buffers a) (arena a s) (clearView a)

end Quic.DetectLoss.Machine.X86_64

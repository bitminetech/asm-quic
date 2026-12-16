import Proofs.QuicDetectLossTiming
import Proofs.QuicDetectLossARM64NoAck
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

structure ClockState (a : Invocation os) (s : State) (off : Nat) : Prop extends Control a s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  base : reg s 27 = (buffers a).state
  index : reg s 20 = (space a)
  connPtr : reg s 19 = (connection a)
  ptr : reg s 21 = spacePtr a
  view : View (buffers a) (arena a s) (clearView a)
  number : reg s 25 = largest a

theorem AckState.clock {i : Nat} (h : AckState a s i) : ClockState a s i :=
  ⟨h.toControl,h.pc,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩

structure Measured (a : Invocation os) (s : State) : Prop extends ClockState a s 112 where
  recent : reg s 9 = latestW a.input.x
  smooth : reg s 10 = smoothW a.input.x

structure Maximum (a : Invocation os) (s : State) : Prop extends ClockState a s 120 where
  rtt : reg s 9 = maxW a.input.x

structure WithCutoff (a : Invocation os) (s : State) : Prop extends ClockState a s 164 where
  delay : reg s 22 = delayW a.input.x
  cutoff : reg s 23 = cutoffW a.input.x

end Quic.DetectLoss.Machine.ARM64

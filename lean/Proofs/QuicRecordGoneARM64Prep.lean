import Proofs.QuicRecordGoneOwnership
import Proofs.QuicRecordGoneARM64Advance
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {i off : Nat}

structure Prepared (a : Invocation os) (s : State) (i off : Nat) : Prop extends Cursor a s i off where
  stateArg : reg s 0 = (buffers a).state
  requestArg : reg s 1 = (buffers a).arg os.profile
  first : getLocal (buffers a) s.mem 0 = offsetWord a i

structure LossArgs (a : Invocation os) (s : State) (i : Nat) : Prop
    extends Prepared a s i (callOffset .loss) where
  second : getLocal (buffers a) s.mem 8 = conn a
  third : getLocal (buffers a) s.mem 16 = pn a

def frameSite (a : Invocation os) := if (req a).acknowledged then Site.ack else Site.loss

def decision (a : Invocation os) : Nat := if (req a).acknowledged then 172 else 180

theorem ack_test (a : Invocation os) :
    decide (acked a = 0) = (!(req a).acknowledged) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true']
  exact ack_mode a

theorem slot8 (p : Buffers) (os : OS) : p.arg os.profile + 8 = localWord p 8 :=
  local_output p os

theorem slot16 (p : Buffers) (os : OS) : p.arg os.profile + 16 = localWord p 16 := by
  rw [local_arg]
  unfold localWord slot
  rw [BitVec.add_assoc];rfl

theorem fresh_view {m : Bytes} (v : View (buffers a) (arena a t) m) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old m) :
    Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a t) :=
  progress_transport prev v

theorem cursorWord (a : Invocation os) (i : Nat) :
    framePtr a i - (buffers a).state = offsetWord a i := by
  unfold framePtr;bv_omega

theorem connOffset (a : Invocation os) : connection a - (buffers a).state = conn a := by
  change (buffers a).state + conn a - (buffers a).state = _
  bv_omega


end Quic.RecordGone.ARM64
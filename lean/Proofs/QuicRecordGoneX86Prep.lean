import Proofs.QuicRecordGoneOwnership
import Proofs.QuicRecordGoneX86Advance
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat}

structure Prepared (a : Invocation os) (s : Cpu) (i off : Nat) : Prop extends Cursor a s i off where
  stateArg : s.regs.rdi = (buffers a).state
  requestArg : s.regs.rsi = (buffers a).arg os.profile
  first : getLocal (buffers a) s.mem 0 = offsetWord a i

structure LossArgs (a : Invocation os) (s : Cpu) (i : Nat) : Prop
    extends Prepared a s i (callOffset .loss) where
  second : getLocal (buffers a) s.mem 8 = conn a
  third : getLocal (buffers a) s.mem 16 = pn a

def frameSite (a : Invocation os) := if (req a).acknowledged then Site.ack else Site.loss

def decision (a : Invocation os) : Nat := if (req a).acknowledged then 209 else 216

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


end Quic.RecordGone.X86_64
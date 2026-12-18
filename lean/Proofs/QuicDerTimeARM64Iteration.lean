import Proofs.QuicDerTimeARM64Resumed
import Proofs.QuicDerTimeIteration

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


theorem different (a b : Address) :
    ConditionHolds .NE (AddWithCarry64 a (~~~b) true).2 = decide (a ≠ b) := by
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
    ac_rfl
  change (!((AddWithCarry64 a (~~~b) true).1 == 0)) = _
  rw [sub]
  apply Bool.eq_iff_iff.mpr
  simp
  bv_omega

structure Cursor (a : Invocation os) (s : State) (n i : Nat) : Prop where
  pos : reg s 19 = position a.b n i
  width : reg s 20 = BitVec.ofNat 64 (count n i)
  ptr : reg s 21 = a.b.field os.profile i
  stop : reg s 22 = a.b.stage os.profile + 64
  tag : reg s 23 = BitVec.ofNat 64 a.input.tag.toNat
  out : reg s 24 = a.b.output
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18

structure Iteration (a : Invocation os) (s : State) (n i off : Nat) : Prop where
  cursor : Cursor a s n i
  bank : Bank a (bytes s.mem)
  parsed : Parsed os.profile a.b a.input n i (bytes s.mem)
  atPC : At a s off
  stack : s.sp = frameBase a.b

theorem Cursor.resume {n i : Nat} (h : Cursor a s n i) (r : Resumed a s t n i) :
    Cursor a t n i := by
  constructor
  · exact (r.kept.1 19 (by decide) (by decide) (by decide) (by decide)).trans h.pos
  · exact (r.kept.1 20 (by decide) (by decide) (by decide) (by decide)).trans h.width
  · exact (r.kept.1 21 (by decide) (by decide) (by decide) (by decide)).trans h.ptr
  · exact (r.kept.1 22 (by decide) (by decide) (by decide) (by decide)).trans h.stop
  · exact (r.kept.1 23 (by decide) (by decide) (by decide) (by decide)).trans h.tag
  · exact (r.kept.1 24 (by decide) (by decide) (by decide) (by decide)).trans h.out
  · exact (congrArg State.vregs r.kept.2).trans h.vector
  · exact (congrArg State.tpidrEl0 r.kept.2).trans h.thread
  · exact (congrArg State.fpsr r.kept.2).trans h.fpsr
  · exact (r.kept.1 18 (by decide) (by decide) (by decide) (by decide)).trans h.reserved

end Quic.DerTime.ARM64

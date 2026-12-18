import Proofs.QuicFrameCloseX86DrainFrame
import Proofs.QuicFrameCloseScope
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem localCell (e : Loaded load a) (d w : Nat)
    (bound : d + w ≤ 72) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq a.b os]
  exact e.geometry.frameWord (by cases os <;> exact bound) pos

theorem pushedWord (e : Loaded load a) (d : Nat) (hd : 8 ≤ d) (low : d ≤ 32) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have eq : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (72-d) := by
    unfold frameBase
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]
    congr 1
    have diff : BitVec.ofNat 64 72 = BitVec.ofNat 64 (72-d) + BitVec.ofNat 64 d := by
      rw [← BitVec.ofNat_add,Nat.sub_add_cancel (by omega)]
    change _ = -BitVec.ofNat 64 72 + _
    rw [diff]
    bv_omega
  rw [eq]
  exact localCell e _ _ (by omega) (by decide)

theorem chooseLogScope (e : Loaded load a) : Scoped os.profile a.b (chooseLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 57) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 63) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 66) (w := 6) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset e.geometry.event (d := 16) (by change 16+8 ≤ 24;decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 72) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem connectLogScope (e : Loaded load a) : Scoped os.profile a.b (connectLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 6) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 10) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 13) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 16) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 19) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem drainLogScope (e : Loaded load a) : Scoped os.profile a.b (drainLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 79) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr ((nested_cell e).1.write)))) ?_
  exact Scoped.empty

theorem afterDrainLogScope (e : Loaded load a) : Scoped os.profile a.b (afterDrainLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tooLongLogScope (e : Loaded load a) : Scoped os.profile a.b (tooLongLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 86) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkLengthLogScope (e : Loaded load a) : Scoped os.profile a.b (checkLengthLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 32) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inl (inside_offset e.geometry.event (d := 8) (by change 8+8 ≤ 24;decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 37) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 24 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 42) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (localCell e 16 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 47) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem markLogScope (e : Loaded load a) : Scoped os.profile a.b (markLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 49) (w := 8) (by rw [len];decide) (by decide) (singleAccess (.inl (reasonCell e.geometry)))) ?_
  exact Scoped.empty

theorem shiftLogScope (e : Loaded load a) : Scoped os.profile a.b (shiftLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 74) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem pushLogScope (e : Loaded load a) : Scoped os.profile a.b (pushLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (pushedWord e 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (pushedWord e 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (pushedWord e 24 (by decide) (by decide))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (pushedWord e 32 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem decoderLogScope (e : Loaded load a) : Scoped os.profile a.b (decoderLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 22) (w := 5) (by rw [len];decide) (by decide) (singleAccess (.inr ((nested_cell e).1.write)))) ?_
  exact Scoped.empty

theorem exitLogScope (e : Loaded load a) : Scoped os.profile a.b (exitLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 91) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 95) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushedWord e 32 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 97) (w := 2) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushedWord e 24 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 99) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushedWord e 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (Geometry.inStack (pushedWord e 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (e.geometry.observed (d := 101) (w := 1) (by rw [len];decide) (by decide) (singleAccess (.inr (.inr (return_slot e))))) ?_
  exact Scoped.empty

theorem checkStatusLogScope (e : Loaded load a) : Scoped os.profile a.b (checkStatusLog a.b) := by
  have len : (a.b.code os.profile).size = 102 := size os a.b
  refine Scoped.cons (e.geometry.observed (d := 27) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem entryLogScope (e : Loaded load a) : Scoped os.profile a.b (entryLog a.b) :=
  ((pushLogScope e).append (connectLogScope e)).append (decoderLogScope e)

theorem peerLogScope (e : Loaded load a) : Scoped os.profile a.b (peerLog a.b) := by
  apply (chooseLogScope e).append
  split
  · exact shiftLogScope e
  · exact Scoped.empty

theorem acceptLogScope (e : Loaded load a) : Scoped os.profile a.b (acceptLog a.b) :=
  ((markLogScope e).append (peerLogScope e)).append (drainLogScope e)

end Quic.FrameClose.X86_64

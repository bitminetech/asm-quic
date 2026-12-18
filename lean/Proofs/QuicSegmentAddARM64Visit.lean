import Proofs.QuicSegmentAddARM64Cross
import Proofs.QuicSegmentAddARM64Finish


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


variable {pos anchor node : Nat} {ns : List Nat} {m : Bytes}

theorem stopBound (e : Loaded load a) : a.x.request.stop < 2^64 := by
  obtain ⟨v⟩ := e.input.valid
  exact Nat.lt_trans v.limit (by unfold StreamRead.streamLimit;decide)

theorem headBounds (e : Loaded load a) (c : Cursor a.x m pos anchor (node :: ns)) :
    0 < node ∧ node < 2^64 ∧ left a.x.arena node < right a.x.arena node ∧
      right a.x.arena node < 2^64 := by
  obtain ⟨pos,fit,_,lt,lim,_⟩ := c.head
  have := e.input.fits e.geometry
  exact ⟨pos,by omega,lt,Nat.lt_trans lim (by unfold StreamRead.streamLimit;decide)⟩

def probeLog (b : Buffers) (anchor : Nat) :=
  finishedLog b ++ (linkLog b anchor ++ isNullLog b)

theorem probe (e : Loaded load a) (c : Cursor a.x m pos anchor ns)
    (it : Iteration a s 56 m pos anchor) (more : pos < a.x.request.stop) :
    ∃ t, Runs a (probeLog a.b anchor) s t ∧
      Scoped os.profile a.b (probeLog a.b anchor) ∧
      Linked a t m pos anchor (StreamDropRx.first ns)
        (if StreamDropRx.first ns = 0 then 144 else 72) := by
  have stop := stopBound e
  obtain ⟨u,r,d⟩ := finished e it (Nat.lt_trans more stop) stop
  rw [if_neg (Nat.not_le.mpr more)] at d
  obtain ⟨v,q,l⟩ := readLink e c d
  have bound : StreamDropRx.first ns < 2^64 := by
    cases ns with
    | nil => exact (by change 0 < 2^64;decide)
    | cons => exact (headBounds e c).2.1
  obtain ⟨t,w,z⟩ := isNull e l bound
  exact ⟨t,r.append (q.append w),(finishedScope e).append ((linkScope e c).append (isNullScope e)),z⟩

def visitLog (b : Buffers) (anchor node : Nat) :=
  probeLog b anchor ++ (nodeLog b node ++ behindLog b)

theorem visit (e : Loaded load a) (c : Cursor a.x m pos anchor (node :: ns))
    (it : Iteration a s 56 m pos anchor) (more : pos < a.x.request.stop) :
    ∃ t, Runs a (visitLog a.b anchor node) s t ∧
      Scoped os.profile a.b (visitLog a.b anchor node) ∧
      Inspect a t m pos anchor node (if right a.x.arena node ≤ pos then 124 else 96) := by
  obtain ⟨nz,_,_,high⟩ := headBounds e c
  obtain ⟨u,r,f,l⟩ := probe e c it more
  rw [show StreamDropRx.first (node :: ns) = node from rfl,if_neg (Nat.ne_of_gt nz)] at l
  obtain ⟨v,q,d⟩ := readNode e c l
  obtain ⟨t,w,z⟩ := behind e d d.high (Nat.lt_trans more (stopBound e)) high
  exact ⟨t,r.append (q.append w),f.append ((nodeScope e c).append (behindScope e)),z⟩

def aheadLog (b : Buffers) (anchor node : Nat) :=
  visitLog b anchor node ++ hasGapLog b

theorem ahead (e : Loaded load a) (c : Cursor a.x m pos anchor (node :: ns))
    (it : Iteration a s 56 m pos anchor) (more : pos < a.x.request.stop)
    (lt : pos < right a.x.arena node) :
    ∃ t, Runs a (aheadLog a.b anchor node) s t ∧
      Scoped os.profile a.b (aheadLog a.b anchor node) ∧
      Inspect a t m pos anchor node (if pos < left a.x.arena node then 132 else 104) := by
  obtain ⟨u,r,f,l⟩ := visit e c it more
  rw [if_neg (Nat.not_le.mpr lt)] at l
  obtain ⟨_,_,low,high⟩ := headBounds e c
  obtain ⟨t,q,d⟩ := hasGap e l l.low (Nat.lt_trans lt high) (Nat.lt_trans low high)
  exact ⟨t,r.append q,f.append (hasGapScope e),d⟩

def overlapLog (b : Buffers) (anchor node : Nat) :=
  aheadLog b anchor node ++ coveredLog b

theorem overlap (e : Loaded load a) (c : Cursor a.x m pos anchor (node :: ns))
    (it : Iteration a s 56 m pos anchor) (more : pos < a.x.request.stop)
    (le : left a.x.arena node ≤ pos) (lt : pos < right a.x.arena node) :
    ∃ t, Runs a (overlapLog a.b anchor node) s t ∧
      Scoped os.profile a.b (overlapLog a.b anchor node) ∧
      Inspect a t m pos anchor node (if a.x.request.stop ≤ right a.x.arena node then 256 else 112) := by
  obtain ⟨u,r,f,l⟩ := ahead e c it more lt
  rw [if_neg (Nat.not_lt.mpr le)] at l
  obtain ⟨t,q,d⟩ := covered e l l.high (headBounds e c).2.2.2 (stopBound e)
  exact ⟨t,r.append q,f.append (coveredScope e),d⟩

end Quic.SegmentAdd.ARM64

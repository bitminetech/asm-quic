import Proofs.QuicSegmentAddRISCV64Cross
import Proofs.QuicSegmentAddRISCV64Finish


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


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
    (it : Iteration a s 60 m pos anchor) (more : pos < a.x.request.stop) :
    ∃ t, Runs a (probeLog a.b anchor) s t ∧
      Scoped .linuxRV a.b (probeLog a.b anchor) ∧
      Linked a t m pos anchor (StreamDropRx.first ns)
        (if StreamDropRx.first ns = 0 then 116 else 72) := by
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
    (it : Iteration a s 60 m pos anchor) (more : pos < a.x.request.stop) :
    ∃ t, Runs a (visitLog a.b anchor node) s t ∧
      Scoped .linuxRV a.b (visitLog a.b anchor node) ∧
      Inspect a t m pos anchor node (if right a.x.arena node ≤ pos then 106 else 90) := by
  obtain ⟨nz,_,_,high⟩ := headBounds e c
  obtain ⟨u,r,f,l⟩ := probe e c it more
  rw [show StreamDropRx.first (node :: ns) = node from rfl,if_neg (Nat.ne_of_gt nz)] at l
  obtain ⟨v,q,d⟩ := readNode e c l
  obtain ⟨t,w,z⟩ := behind e d (Nat.lt_trans more (stopBound e)) high
  exact ⟨t,r.append (q.append w),f.append ((nodeScope e c).append (behindScope e)),z⟩

def aheadLog (b : Buffers) (anchor node : Nat) :=
  visitLog b anchor node ++ hasGapLog b

theorem ahead (e : Loaded load a) (c : Cursor a.x m pos anchor (node :: ns))
    (it : Iteration a s 60 m pos anchor) (more : pos < a.x.request.stop)
    (lt : pos < right a.x.arena node) :
    ∃ t, Runs a (aheadLog a.b anchor node) s t ∧
      Scoped .linuxRV a.b (aheadLog a.b anchor node) ∧
      Inspect a t m pos anchor node (if pos < left a.x.arena node then 110 else 94) := by
  obtain ⟨u,r,f,l⟩ := visit e c it more
  rw [if_neg (Nat.not_le.mpr lt)] at l
  obtain ⟨_,_,low,high⟩ := headBounds e c
  obtain ⟨t,q,d⟩ := hasGap e l (Nat.lt_trans lt high) (Nat.lt_trans low high)
  exact ⟨t,r.append q,f.append (hasGapScope e),d⟩

def overlapLog (b : Buffers) (anchor node : Nat) :=
  aheadLog b anchor node ++ coveredLog b

theorem overlap (e : Loaded load a) (c : Cursor a.x m pos anchor (node :: ns))
    (it : Iteration a s 60 m pos anchor) (more : pos < a.x.request.stop)
    (le : left a.x.arena node ≤ pos) (lt : pos < right a.x.arena node) :
    ∃ t, Runs a (overlapLog a.b anchor node) s t ∧
      Scoped .linuxRV a.b (overlapLog a.b anchor node) ∧
      Inspect a t m pos anchor node (if a.x.request.stop ≤ right a.x.arena node then 194 else 98) := by
  obtain ⟨u,r,f,l⟩ := ahead e c it more lt
  rw [if_neg (Nat.not_lt.mpr le)] at l
  obtain ⟨t,q,d⟩ := covered e l (headBounds e c).2.2.2 (stopBound e)
  exact ⟨t,r.append q,f.append (coveredScope e),d⟩

end Quic.SegmentAdd.RISCV64

import Proofs.QuicSegmentAddRISCV64Visit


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

def returnLog (b : Buffers) := successLog b ++ (writeLog b ++ exitLog b)

def finishLog (b : Buffers) := (finishedLog b ++ returnLog b).map Observation.step

def coveredEndLog (b : Buffers) (anchor node : Nat) :=
  (overlapLog b anchor node ++ returnLog b).map Observation.step

def skipLog (b : Buffers) (anchor pos node edge : Nat) :=
  (if edge ≤ pos then visitLog b anchor node ++ followLog b
   else overlapLog b anchor node ++ (crossLog b ++ followLog b)).map Observation.step

theorem returnScope (e : Loaded load a) : Scoped .linuxRV a.b (returnLog a.b) :=
  (successScope e).append ((writeScope e).append (exitScope e))

theorem finishStep (e : Loaded load a) (c : Cursor a.x m pos anchor ns)
    (it : Iteration a s 60 m pos anchor) (done : a.x.request.stop ≤ pos) :
    ∃ t, Route engine .linuxRV a.b (children a) (finishLog a.b) s t ∧ Final a t ∧ cost (finishLog a.b) ≤ 64 := by
  have stop := stopBound e
  obtain ⟨u,r,d⟩ := finished e it (Nat.lt_of_le_of_lt c.hi stop) stop
  rw [if_pos done] at d
  obtain ⟨t,q,f⟩ := success e d.active d.arena (c.endResult done)
  refine ⟨t,.block (r.append q) ((finishedScope e).append (returnScope e)),f,?_⟩
  rw [finishLog,cost_steps]
  apply Nat.le_of_ble_eq_true; rfl

theorem coveredStep (e : Loaded load a) (c : Cursor a.x m pos anchor (node :: ns))
    (it : Iteration a s 60 m pos anchor) (more : pos < a.x.request.stop)
    (le : left a.x.arena node ≤ pos) (done : a.x.request.stop ≤ right a.x.arena node) :
    ∃ t, Route engine .linuxRV a.b (children a) (coveredEndLog a.b anchor node) s t ∧ Final a t ∧
      cost (coveredEndLog a.b anchor node) ≤ 64 := by
  obtain ⟨u,r,scope,d⟩ := overlap e c it more le (Nat.lt_of_lt_of_le more done)
  rw [if_pos done] at d
  obtain ⟨t,q,f⟩ := success e d.link.iter.active d.link.iter.arena (c.coveredEnd more le done)
  refine ⟨t,.block (r.append q) (scope.append (returnScope e)),f,?_⟩
  rw [coveredEndLog,cost_steps]
  apply Nat.le_of_ble_eq_true; rfl

theorem skipStepPath (e : Loaded load a) (c : Cursor a.x m pos anchor (node :: ns))
    (it : Iteration a s 60 m pos anchor) (more : pos < a.x.request.stop)
    (le : left a.x.arena node ≤ pos) (lt : right a.x.arena node < a.x.request.stop) :
    ∃ t, Route engine .linuxRV a.b (children a) (skipLog a.b anchor pos node (right a.x.arena node)) s t ∧
      Iteration a t 60 m (max pos (right a.x.arena node)) node ∧
      cost (skipLog a.b anchor pos node (right a.x.arena node)) ≤ 64 := by
  unfold skipLog
  by_cases past : right a.x.arena node ≤ pos
  · obtain ⟨u,r,scope,d⟩ := visit e c it more
    rw [if_pos past] at d
    obtain ⟨t,q,f⟩ := follow e d.link.iter d.addr
    rw [if_pos past,Nat.max_eq_left past]
    refine ⟨t,.block (r.append q) (scope.append (followScope e)),f,?_⟩
    rw [cost_steps]
    apply Nat.le_of_ble_eq_true; rfl
  · have aheadOf := Nat.lt_of_not_le past
    obtain ⟨u,r,scope,d⟩ := overlap e c it more le aheadOf
    rw [if_neg (Nat.not_le.mpr lt)] at d
    obtain ⟨v,q,mid,addr⟩ := cross e d c.lo (Nat.le_of_lt aheadOf) d.high
    obtain ⟨t,w,f⟩ := follow e mid addr
    rw [if_neg past,Nat.max_eq_right (Nat.le_of_lt aheadOf)]
    refine ⟨t,.block (r.append (q.append w)) (scope.append ((crossScope e).append (followScope e))),f,?_⟩
    rw [cost_steps]
    apply Nat.le_of_ble_eq_true; rfl

end Quic.SegmentAdd.RISCV64

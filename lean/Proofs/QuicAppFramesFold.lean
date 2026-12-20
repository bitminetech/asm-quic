import Proofs.QuicAppFramesPairedVisit

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)

def scan (b : Buffers) (orig : Bytes) (q : State) (xs : List Slot) :=
  (xs.map (entry (originalView b orig))).foldl (AppFrames.visit (readRequest b orig)) q

def scanBudget (arena : Nat) : List Slot → Nat
  | [] => 3
  | .unassigned _ :: xs => 22 + scanBudget arena xs
  | .assigned src _ _ :: xs =>
    22 + (168*arena + 48*src.queue.written + 6412) + scanBudget arena xs

theorem assignedId (src : StreamOut.Source) : src.id.toBitVec ≠ 0xffffffffffffffff := by
  intro eq
  have hi := src.idBound
  have bad : src.id.toNat = 18446744073709551615 := congrArg BitVec.toNat eq
  omega

theorem tailFresh {x : Slot} {xs : List Slot} (unique : ((x::xs).map Slot.index).Nodup)
    {ys : List Slot} (sub : ∀ y ∈ x::xs, y ∈ ys) :
    ∀ y ∈ xs, y ∈ ys ∧ y.index ≠ x.index := by
  intro y hy
  refine ⟨sub y (List.mem_cons_of_mem _ hy),fun eq => ?_⟩
  exact (List.nodup_cons.mp unique).1 (List.mem_map.mpr ⟨y,hy,eq⟩)

end Quic.AppFrames.Registered

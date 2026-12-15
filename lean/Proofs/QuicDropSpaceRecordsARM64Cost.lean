import Expected.QuicDropSpaceRecordsARM64Plan
import Proofs.QuicDropSpaceRecordsGeometry

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

theorem turnBound (k : Public) (i : Nat) : (visit k i).length ≤ 96 := by
  simp only [visit,choose,lookup,probe,clear,subtract,test,selectSpace,Quic.RecordAt.ARM64.expectedTrace,
    List.length_append,List.length_cons,List.length_nil,List.length_map]
  repeat (any_goals split)
  all_goals simp

open Quic.RingTidy.ARM64 in
theorem scanBound (base : Word) (address : Nat → Word) (live : Nat → Bool)
    (capacity head n : Nat) : (scanTrace base address live capacity head n).length ≤ 11*n + 6 := by
  induction n generalizing head with
  | zero => simp [scanTrace]
  | succ n ih =>
    rw [scanTrace]
    split
    · simp only [List.length_cons,List.length_nil];omega
    · have := ih (RingTidy.advanceHead capacity head)
      simp only [retireTrace,List.length_append,List.length_map,List.length_cons,List.length_nil]
      omega

theorem exitBound (k : Public) : (finish k).length ≤ 88 + 32*k.r.count := by
  have := scanBound (k.b.base-80) (slotAddress k.b k.r) (active k) k.r.capacity k.r.head k.r.count
  simp only [finish,test,spaceEvents,zeroEvents,tidyEvents,tidyTrace,restore,List.length_append,
    List.length_map,List.length_nil,List.length_cons]
  split <;> simp only [List.length_nil,List.length_append,List.length_map,List.length_cons] <;> omega

end Quic.DropSpaceRecords.ARM64

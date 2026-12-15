import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

theorem paidSum (c : Call os) (i : Nat) (hi : i ≤ c.a.r.count) :
    paid c.a.key i = (sweep c.a.data c.a.q c.a.r i).2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have row : c.a.key.record i = publicRecord (info c.a.data c.a.r i) := by
      simp only [Registered.Input.key,info,if_pos (show i < c.a.r.count from hi)]
    simp only [paid,row,ih (by omega),sweep]
    rfl

theorem turnBound (k : Public) (i : Nat) : (visit k i).length ≤ 96 := by
  simp only [visit,choose,debit]
  repeat (any_goals split)
  all_goals simp [events,guardRows,lookupRows,recordTrace,widen,Quic.RecordAt.X86_64.expectedTrace,
    List.zipWith,probeRows,selectRows,clearRows,subRows,storeRows]

open Quic.RingTidy.X86_64 in
theorem scanBound (base : Val) (p : Nat → Val) (live : Nat → Bool)
    (capacity head n : Nat) : (scanTrace base p live capacity head n).length ≤ 14*n + 2 := by
  induction n generalizing head with
  | zero => simp [scanTrace,traceGuard]
  | succ n ih =>
    have := ih (RingTidy.advanceHead capacity head)
    simp only [scanTrace,traceRetire]
    repeat (any_goals split)
    all_goals simp [traceGuard,traceProbe] <;> omega

theorem exitBound (k : Public) : (finish k).length ≤ 88 + 32*k.r.count := by
  have := scanBound (k.b.base-80#64) (slotAddress k) (Registered.active k) k.r.capacity k.r.head k.r.count
  unfold finish
  split <;> simp [events,guardRows,spaceRows,zeroRows,tidyRows,tidyTrace,endRows,widen,spaceTrace,List.zipWith] <;> omega

end Quic.DropSpaceRecords.X86_64

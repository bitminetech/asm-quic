import Proofs.QuicFramesOutRISCV64AckTimer
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutWord

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)


def planPC : AckPlan → Nat
  | .send => 142
  | .query => 116
  | .skip => 474

def clockLog (b : Buffers) :=
  if b.space ≠ 2 then ackSpaceLog b else ackSpaceLog b ++ ackTimerLog b

def scheduleLog (b : Buffers) :=
  (loadCountLog b ++ ackNowLog b) ++
    if b.gate.spaceFlags &&& 16 ≠ 0 then []
    else countTestLog b ++ if b.ackCount = 0 then [] else clockLog b

theorem checkSpace (e : Loaded l a) (c : Children RAMMachine) (h : Opened l a s 98) :
    ∃ t, Route engine .linuxRV a.b c ((clockLog a.b).map Observation.step) s t ∧
      Opened l a t (if a.b.space ≠ 2 then 142
        else if a.b.ackAt.toNat ≤ a.b.now then 142 else 116) := by
  obtain ⟨u,path,mem,go⟩ := ackSpace e h.1
  by_cases app : a.b.space ≠ 2
  · rw [if_pos app] at go
    rw [clockLog,if_pos app,if_pos app]
    exact ⟨u,.block path (ackSpaceScope e),h.next mem go⟩
  · rw [if_neg app] at go
    rw [clockLog,if_neg app,if_neg app,List.map_append]
    obtain ⟨t,timer,done⟩ := ackTimer e (h.next mem go)
    exact ⟨t,.append (.block path (ackSpaceScope e)) (.block timer (ackTimerScope e)),done⟩

theorem scheduleRun (e : Loaded l a) (c : Children RAMMachine) (h : Opened l a s 78) :
    ∃ t, Route engine .linuxRV a.b c ((scheduleLog a.b).map Observation.step) s t ∧
      Opened l a t (planPC (schedule a.b)) := by
  obtain ⟨u,path,go,value⟩ := loadCount e h
  obtain ⟨v,flags,mem,keep,act⟩ := ackNow e go.1 (go.ackData e).flags
  have eq : a.b.gate.spaceFlags.toBitVec &&& 16 = 0 ↔ a.b.gate.spaceFlags &&& 16 = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  have first : Route engine .linuxRV a.b c (((loadCountLog a.b) ++ ackNowLog a.b).map Observation.step) s v :=
    .block (path.append flags) ((loadCountScope e).append (ackNowScope e))
  unfold scheduleLog schedule
  by_cases instant : a.b.gate.spaceFlags &&& 16 ≠ 0
  · rw [if_pos (mt eq.mp instant)] at act
    rw [if_pos instant,if_pos instant,List.append_nil]
    exact ⟨v,first,go.next mem act⟩
  · rw [if_neg (mt (fun ne => mt eq.mpr ne) instant)] at act
    rw [if_neg instant,if_neg instant,List.map_append]
    obtain ⟨w,test,memory,step⟩ := countTest e act (keep _ value)
    by_cases empty : a.b.ackCount = 0
    · rw [if_pos empty] at step
      rw [if_pos empty,if_pos empty,List.append_nil]
      exact ⟨w,.append first (.block test (countTestScope e)),go.next (memory.trans mem) step⟩
    · rw [if_neg empty] at step
      rw [if_neg empty,if_neg empty,List.map_append]
      obtain ⟨t,last,done⟩ := checkSpace e c (go.next (memory.trans mem) step)
      refine ⟨t,.append first (.append (.block test (countTestScope e)) last),?_⟩
      rw [apply_ite planPC,apply_ite planPC]
      exact done

def ackPrefix (a : Invocation) :=
  (phaseTrace a ++ rangesLog a.b) ++ if a.b.ranges.length = 0 then [] else scheduleLog a.b

theorem enterAck (e : Loaded l a) (c : Children RAMMachine) (phase : a.b.phase ≠ 3) :
    ∃ t, Route engine .linuxRV a.b c ((ackPrefix a).map Observation.step) a.initial t ∧
      Opened l a t (planPC (ackPlan a.b)) := by
  obtain ⟨u,first,go⟩ := dispatch e c
  rw [if_neg phase] at go
  obtain ⟨v,test,after⟩ := dispatchAck e c go
  unfold ackPrefix ackPlan
  by_cases empty : a.b.ranges.length = 0
  · rw [if_pos empty] at after
    rw [if_pos empty,if_pos empty,List.append_nil,List.map_append]
    exact ⟨v,.append first test,after⟩
  · rw [if_neg empty] at after
    rw [if_neg empty,if_neg empty,List.map_append,List.map_append]
    obtain ⟨t,last,done⟩ := scheduleRun e c after
    exact ⟨t,.append (.append first test) last,done⟩

end Quic.FramesOut.RISCV64

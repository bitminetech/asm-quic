import Proofs.QuicAppFramesRISCV64RetireTest
import Proofs.QuicAppFramesRISCV64GateCheck

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)
variable {n : Nat}


variable {m : Bytes}

def guardEntry : Control → Nat
  | .done => 68
  | .response => 150
  | .retire => 260
  | .data => 376
  | .streams => 504

def guardLog (b : Buffers) (flags : UInt64) (pending : Bool) : Control → List Event
  | .done => flagDoneLog b ++
      if Control.pendingBit .done flags pending then roomDoneLog b else []
  | .response => flagResponseLog b ++
      if Control.pendingBit .response flags pending then roomResponseLog b else []
  | .retire => flagRetireLog b ++
      if Control.pendingBit .retire flags pending then roomRetireLog b else []
  | .data => flagDataLog b ++
      if Control.pendingBit .data flags pending then roomDataLog b else []
  | .streams => flagStreamsLog b ++
      if Control.pendingBit .streams flags pending then roomStreamsLog b else []

theorem guardScope (e : Loaded l a) (flags : UInt64) (pending : Bool) (c : Control) :
    Scoped .linuxRV a.b (guardLog a.b flags pending c) := by
  cases c <;> rw [guardLog]
  · apply (flagDoneScope e).append
    split; exact roomDoneScope e; exact .empty
  · apply (flagResponseScope e).append
    split; exact roomResponseScope e; exact .empty
  · apply (flagRetireScope e).append
    split; exact roomRetireScope e; exact .empty
  · apply (flagDataScope e).append
    split; exact roomDataScope e; exact .empty
  · apply (flagStreamsScope e).append
    split; exact roomStreamsScope e; exact .empty

theorem guardLength (b : Buffers) (flags : UInt64) (pending : Bool) (c : Control) :
    (guardLog b flags pending c).length ≤ 10 := by
  cases c <;> rw [guardLog] <;> split <;> exact Nat.le_of_ble_eq_true rfl

def Prepared (a : Invocation) (m : Bytes) (t : RAMMachine) (c : Control) :=
  Installed .linuxRV a.b m (bytes a t) (controlSlots a) ∧
    (c = .retire → HasWord t 22 a.b.q.sequence.toBitVec)

theorem checkControl (e : Loaded l a) (c : Control) (h : Active l a s (guardEntry c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) {flags : UInt64} {pending : Bool}
    (data : guardWord a.b s a = flags.toBitVec)
    (word : mappedBytes (mapping a s) (a.b.connection+224) 8 = retireWord a.b.q pending) (fit : n ≤ a.b.q.room) :
    let go := c.check flags pending (a.b.q.room-n)
    ∃ t, Path engine .linuxRV a.b (guardLog a.b flags pending c) s t ∧
      Active l a t (if go then gateStart c else controlEnd c) n ∧
      (if go then Prepared a m t c else Installed .linuxRV a.b m (bytes a t) (controlSlots a)) := by
  dsimp only
  cases c
  case done =>
    obtain ⟨u,first,mem,active⟩ := flagDone e h data
    have test : Control.pendingBit .done flags pending = decide (flags.toBitVec &&& 64 ≠ 0) := rfl
    rw [guardLog,Control.check,test,show Control.reserve .done = 1 from rfl]
    by_cases absent : flags.toBitVec &&& 64 = 0
    · rw [if_pos absent] at active
      simp only [absent,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,
        Bool.false_and,List.append_nil]
      exact ⟨u,first,active,by rw [bytes_mem_congr (mem)];exact bank⟩
    rw [if_neg absent] at active
    simp only [decide_eq_true (show flags.toBitVec &&& 64 ≠ 0 from absent),if_true,Bool.true_and]
    obtain ⟨t,last,same,result⟩ := roomDone e active fit
    by_cases small : a.b.q.room - n < 1
    · rw [if_pos small] at result
      simp only [decide_eq_false (Nat.not_le_of_lt small),Bool.false_eq_true,if_false]
      exact ⟨t,first.append last,result,by rw [bytes_mem_congr (same.trans mem)];exact bank⟩
    rw [if_neg small] at result
    simp only [decide_eq_true (Nat.le_of_not_gt small),if_true]
    refine ⟨t,first.append last,result,?_⟩
    refine ⟨by rw [bytes_mem_congr (same.trans mem)];exact bank,?_⟩
    exact fun eq => nomatch eq
  case response =>
    obtain ⟨u,first,mem,active⟩ := flagResponse e h data
    have test : Control.pendingBit .response flags pending = decide (flags.toBitVec &&& 16384 ≠ 0) := rfl
    rw [guardLog,Control.check,test,show Control.reserve .response = 9 from rfl]
    by_cases absent : flags.toBitVec &&& 16384 = 0
    · rw [if_pos absent] at active
      simp only [absent,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,
        Bool.false_and,List.append_nil]
      exact ⟨u,first,active,by rw [bytes_mem_congr (mem)];exact bank⟩
    rw [if_neg absent] at active
    simp only [decide_eq_true (show flags.toBitVec &&& 16384 ≠ 0 from absent),if_true,Bool.true_and]
    obtain ⟨t,last,same,result⟩ := roomResponse e active fit
    by_cases small : a.b.q.room - n < 9
    · rw [if_pos small] at result
      simp only [decide_eq_false (Nat.not_le_of_lt small),Bool.false_eq_true,if_false]
      exact ⟨t,first.append last,result,by rw [bytes_mem_congr (same.trans mem)];exact bank⟩
    rw [if_neg small] at result
    simp only [decide_eq_true (Nat.le_of_not_gt small),if_true]
    refine ⟨t,first.append last,result,?_⟩
    refine ⟨by rw [bytes_mem_congr (same.trans mem)];exact bank,?_⟩
    exact fun eq => nomatch eq
  case retire =>
    obtain ⟨u,first,mem,seqAt,active⟩ := flagRetire e h word
    simp only [retireAbsent] at active
    have test : Control.pendingBit .retire flags pending = pending := rfl
    rw [guardLog,Control.check,test,show Control.reserve .retire = 9 from rfl]
    by_cases absent : pending = false
    · rw [if_pos absent] at active
      simp only [absent,Bool.false_eq_true,if_false,
        Bool.false_and,List.append_nil]
      exact ⟨u,first,active,by rw [bytes_mem_congr (mem)];exact bank⟩
    rw [if_neg absent] at active
    have yes : pending = true := by cases pending <;> simp_all only [not_true_eq_false,not_false_eq_true]
    simp only [yes,retireWord,if_true] at seqAt
    simp only [yes,if_true,Bool.true_and]
    obtain ⟨t,last,same,regEq,result⟩ := roomRetire e active fit seqAt
    by_cases small : a.b.q.room - n < 9
    · rw [if_pos small] at result
      simp only [decide_eq_false (Nat.not_le_of_lt small),Bool.false_eq_true,if_false]
      exact ⟨t,first.append last,result,by rw [bytes_mem_congr (same.trans mem)];exact bank⟩
    rw [if_neg small] at result
    simp only [decide_eq_true (Nat.le_of_not_gt small),if_true]
    refine ⟨t,first.append last,result,?_⟩
    refine ⟨by rw [bytes_mem_congr (same.trans mem)];exact bank,?_⟩
    exact fun _ => regEq
  case data =>
    obtain ⟨u,first,mem,active⟩ := flagData e h data
    have test : Control.pendingBit .data flags pending = decide (flags.toBitVec &&& 128 ≠ 0) := rfl
    rw [guardLog,Control.check,test,show Control.reserve .data = 9 from rfl]
    by_cases absent : flags.toBitVec &&& 128 = 0
    · rw [if_pos absent] at active
      simp only [absent,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,
        Bool.false_and,List.append_nil]
      exact ⟨u,first,active,by rw [bytes_mem_congr (mem)];exact bank⟩
    rw [if_neg absent] at active
    simp only [decide_eq_true (show flags.toBitVec &&& 128 ≠ 0 from absent),if_true,Bool.true_and]
    obtain ⟨t,last,same,result⟩ := roomData e active fit
    by_cases small : a.b.q.room - n < 9
    · rw [if_pos small] at result
      simp only [decide_eq_false (Nat.not_le_of_lt small),Bool.false_eq_true,if_false]
      exact ⟨t,first.append last,result,by rw [bytes_mem_congr (same.trans mem)];exact bank⟩
    rw [if_neg small] at result
    simp only [decide_eq_true (Nat.le_of_not_gt small),if_true]
    refine ⟨t,first.append last,result,?_⟩
    refine ⟨by rw [bytes_mem_congr (same.trans mem)];exact bank,?_⟩
    exact fun eq => nomatch eq
  case streams =>
    obtain ⟨u,first,mem,active⟩ := flagStreams e h data
    have test : Control.pendingBit .streams flags pending = decide (flags.toBitVec &&& 256 ≠ 0) := rfl
    rw [guardLog,Control.check,test,show Control.reserve .streams = 9 from rfl]
    by_cases absent : flags.toBitVec &&& 256 = 0
    · rw [if_pos absent] at active
      simp only [absent,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,
        Bool.false_and,List.append_nil]
      exact ⟨u,first,active,by rw [bytes_mem_congr (mem)];exact bank⟩
    rw [if_neg absent] at active
    simp only [decide_eq_true (show flags.toBitVec &&& 256 ≠ 0 from absent),if_true,Bool.true_and]
    obtain ⟨t,last,same,result⟩ := roomStreams e active fit
    by_cases small : a.b.q.room - n < 9
    · rw [if_pos small] at result
      simp only [decide_eq_false (Nat.not_le_of_lt small),Bool.false_eq_true,if_false]
      exact ⟨t,first.append last,result,by rw [bytes_mem_congr (same.trans mem)];exact bank⟩
    rw [if_neg small] at result
    simp only [decide_eq_true (Nat.le_of_not_gt small),if_true]
    refine ⟨t,first.append last,result,?_⟩
    refine ⟨by rw [bytes_mem_congr (same.trans mem)];exact bank,?_⟩
    exact fun eq => nomatch eq

end Quic.AppFrames.RISCV64

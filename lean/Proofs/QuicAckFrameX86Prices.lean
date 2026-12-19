import Proofs.QuicAckFrameX86Complete

namespace Quic.AckFrame.X86_64

open X86
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)

theorem priceAdd (x y : List (Observation CallLog)) :
    cost charge (x ++ y) = cost charge x + cost charge y := by
  simp only [cost,List.map_append,List.sum_append]

theorem priceNil : cost charge [] = 0 := rfl

theorem priceSteps (es : List Event) :
    cost charge (es.map Observation.step) = es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.length_cons]
    change 1 + cost charge (es.map Observation.step) = _
    rw [ih,Nat.add_comm]

theorem priceCall (k : Callee) (es : CallLog) :
    cost charge [.nested k es] = charge es := Nat.add_zero _

theorem length_amountLog (p : Profile) (b : Buffers) :
    (amountLog p b).length = 2 := rfl
theorem length_answerLog (b : Buffers) :
    (answerLog b).length = 2 := rfl
theorem length_backLog (p : Profile) (b : Buffers) :
    (backLog p b).length = 2 := rfl
theorem length_finishLog (b : Buffers) (k : Fin 6) :
    (finishLog b k).length = 1 := rfl
theorem length_countLog (b : Buffers) :
    (countLog b).length = 5 := rfl
theorem length_counterLog (p : Profile) (b : Buffers) :
    (counterLog p b).length = 2 := rfl
theorem length_clockLog (b : Buffers) :
    (clockLog b).length = 3 := rfl
theorem length_enterLog (p : Profile) (b : Buffers) (k : Fin 6) :
    (enterLog p b k).length = 6 := rfl
theorem length_roomLog (b : Buffers) :
    (roomLog b).length = 1 := rfl
theorem length_exitLog (p : Buffers) :
    (exitLog p).length = 6 := rfl
theorem length_skipLog (b : Buffers) :
    (skipLog b).length = 1 := rfl
theorem length_readyLog (b : Buffers) :
    (readyLog b).length = 2 := rfl
theorem length_gapLog (b : Buffers) (i : Nat) :
    (gapLog b i).length = 5 := rfl
theorem length_guardLog (p : Profile) (b : Buffers) :
    (guardLog p b).length = 2 := rfl
theorem length_tagLog (b : Buffers) (x : Input) :
    (tagLog b x).length = 3 := rfl
theorem length_pushLog (p : Buffers) :
    (pushLog p).length = 4 := rfl
theorem length_scaleLog (b : Buffers) :
    (scaleLog b).length = 3 := rfl
theorem length_sendLog (p : Profile) (b : Buffers) (k : Fin 6) :
    (sendLog p b k).length = 7 := rfl
theorem length_spaceLog (b : Buffers) :
    (spaceLog b).length = 3 := rfl
theorem length_firstSpanLog (b : Buffers) (i : Nat) :
    (firstSpanLog b i).length = 3 := rfl
theorem length_laterSpanLog (b : Buffers) (i : Nat) :
    (laterSpanLog b i).length = 3 := rfl
theorem length_testLog (b : Buffers) :
    (testLog b).length = 9 := rfl
theorem length_moveTimeLog (b : Buffers) :
    (moveTimeLog b).length = 1 := rfl
theorem length_walkStep (p : Profile) (b : Buffers) (k : Fin 6) (off i : Nat) :
    (walkStep p b k off i).length = 1 := rfl
theorem length_resetLog (b : Buffers) :
    (resetLog b).length = 1 := rfl
theorem length_capLog (b : Buffers) :
    (capLog b).length = 1 := rfl

variable (p : Profile) (b : Buffers)

theorem walkPrice (k : Fin 6) (off i n : Nat) :
    (walkLog p b k off i n).length ≤ 1 + 7*n := by
  induction n generalizing i with
  | zero => simp [walkLog]
  | succ n ih =>
    rw [walkLog,List.length_append,length_walkStep]
    have := ih (i+1)
    omega

theorem emitPrice (k : Fin 6) (v : Varint) (off : Nat) :
    cost charge (emitLog p b k v off) ≤ 144 := by
  have walk := walkPrice p b k off 0 (Varint.encodeList v).length
  have len := length_le v
  simp only [emitLog,transferLog,priceAdd,priceSteps,priceCall,charge,length_sendLog,
    copyLog,List.length_append,length_enterLog,length_finishLog]
  omega

theorem preparePrice (x : Input) : (prepareLog p b x).length ≤ 14 := by
  simp only [prepareLog,List.length_append,length_countLog,length_counterLog,length_tagLog,
    limitLog,List.length_cons]
  split <;> simp

theorem timePrice (x : Input) : (delayLog b x).length ≤ 20 := by
  simp only [delayLog,timeLog,List.length_append,length_spaceLog,length_moveTimeLog]
  split
  · simp only [elapsedLog,scaledLog,List.length_append,length_scaleLog,length_clockLog]
    split <;> split <;> simp [length_capLog,length_resetLog]
  · simp

theorem headerPrice (hv : Valid x) : cost charge (headerLog p b hv) ≤ 640 := by
  simp only [headerLog,firstLog,delayFieldLog,amountFieldLog,firstSpanFieldLog,
    length_amountLog,length_firstSpanLog,priceAdd,priceSteps]
  have prep := preparePrice p b x; have clock := timePrice b x
  have a := emitPrice p b 0 x.first.high (x.start+1)
  have d := emitPrice p b 1 (delay x) (x.start+(firstBytes x).length)
  have n := emitPrice p b 2 (countField hv) (x.start+(delayBytes x).length)
  have f := emitPrice p b 3 (span x.first) (x.start+(amountBytes hv).length)
  omega

theorem pairPrice (i : Nat) (a r : Interval) (off : Nat) :
    cost charge (pairLog p b i a r off) ≤ 297 := by
  simp only [pairLog,laterSpanFieldLog,length_gapLog,length_laterSpanLog,priceAdd,priceSteps]

  have g := emitPrice p b 4 (gap a.low r) off
  have d := emitPrice p b 5 (span r) (off+(Varint.encodeList (gap a.low r)).length)
  omega

theorem rangesPrice (i : Nat) (a : Interval) (off : Nat) (rs : List Interval) :
    cost charge (rangesLog p b i a off rs) ≤ 2 + 302*rs.length := by
  induction rs generalizing i a off with
  | nil => rw [rangesLog,priceSteps,length_guardLog];decide
  | cons r rs ih =>
    simp only [rangesLog,priceAdd,priceSteps,length_guardLog,length_backLog,List.length_cons]
    have pair := pairPrice p b i a r off
    have tail := ih (i+1) r (off+(Varint.encodeList (gap a.low r)).length+(Varint.encodeList (span r)).length)
    omega

theorem bounded (hv : Valid x) : cost charge (history p b hv) ≤ 4096 := by
  rw [history,priceAdd,priceSteps]
  simp only [entryLog,List.length_append,length_pushLog,length_testLog,length_roomLog]
  split
  · simp only [priceSteps,List.length_append,length_skipLog,length_answerLog,length_exitLog]
    decide
  · simp only [buildLog,priceAdd,priceSteps,List.length_append,length_readyLog,length_answerLog,
      length_exitLog]
    have cap : (selected x).length ≤ 11 :=
      by rw [selected,List.length_take];exact Nat.le_trans (Nat.min_le_right _ _) hv.count
    have header := headerPrice p b hv
    have rest := rangesPrice p b 0 x.first (x.start+(headerBytes hv).length) (selected x)
    omega

end Quic.AckFrame.X86_64

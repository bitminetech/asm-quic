import Proofs.QuicOnLossTimerRISCV64Prices
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 25000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {z : Environment a}

theorem priceTurn (a : Invocation) (z : Environment a) (q : Space) (best : Option Space) :
    cost charge (turnLog (c := children a z) CallLog.space a q best) ≤ 48 := by
  have := price_compareLog a.b (times a) best q
  simp only [turnLog,lookupLog,length_lossSendLog,length_lossRecvLog,length_lossBumpLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append]
  omega

theorem priceFirst (a : Invocation) (z : Environment a) :
    cost charge (firstPart a z) ≤ 192 := by
  let f := times a
  let i := consider f none .initial
  let j := consider f i .handshake
  have hi := priceTurn a z .initial none
  have hh := priceTurn a z .handshake i
  have ha := priceTurn a z .application j
  dsimp only [j,i,f] at hh ha
  simp only [firstPart,startLog,lossScanLog,length_pushLog,length_beginLog,length_lossDecideLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append]
  omega

theorem priceLoss (a : Invocation) (z : Environment a) (de : DetectLog) (ty : TidyLog) (te : TimerEvents) :
    cost charge (lossPart a z de ty te) ≤
      96 + DetectLoss.Machine.RISCV64.count de + ty.length + te.length := by
  simp only [lossPart,lossLog,detectLog,tidyLog,lossRearmLog,length_exitLog,length_detectSendLog,length_tidySendLog,length_lossSendTimerLog,length_timerJoinLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append]
  omega

theorem priceProbeTurn (a : Invocation) (z : Environment a) (f : Space → Address)
    (q : Space) (best : Option Space) (es : PeriodEvents) :
    cost charge (probeTurnLog (c := children a z) CallLog.space CallLog.period a f q best es) ≤
      128 + es.length := by
  have g := price_gateLog a q
  have r := price_periodReceive a q
  have d := price_deadlineLog a q (probeDuration a q)
  have p := price_pickProbeLog a.b f best q
  unfold probeTurnLog
  split <;> simp only [probeBodyLog,lookupLog,eligibleLog,periodPath,probeTurnLog,length_probeSendLog,length_probeRecvLog,length_probeStoreLog,length_periodSendLog,length_probeBumpLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append] <;> omega

theorem priceScan (a : Invocation) (z : Environment a) (f : Space → Address)
    (ei eh ea : PeriodEvents) :
    cost charge (probeScanLog (c := children a z) CallLog.space CallLog.period a f ei eh ea) ≤
      400 + ei.length + eh.length + ea.length := by
  let i := consider f none .initial
  let j := consider f i .handshake
  have hi := priceProbeTurn a z f .initial none ei
  have hh := priceProbeTurn a z f .handshake i eh
  have ha := priceProbeTurn a z f .application j ea
  dsimp only [j,i] at hh ha
  simp only [probeScanLog,length_probeInitLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append]
  omega

theorem pricePick (a : Invocation) (z : Environment a) (best : Option Space) :
    cost charge (selectedPath (c := children a z) CallLog.space a best) ≤ 80 := by
  have := price_fallbackLog a.b (handshakeFlags a)
  cases best <;> simp only [selectedPath,pickPath,keyPath,lookupLog,length_selectedSendLog,length_selectedRecvLog,length_checkBestLog,length_startKeysLog,length_keysSendLog,length_keysRecvLog,length_readKeysLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append] <;> omega

theorem priceRewind (a : Invocation) (z : Environment a) (q : Space) (eu : UnackedEvents) :
    cost charge (rewindPath (c := children a z) CallLog.unacked a q eu) ≤ 32 + eu.length := by
  unfold rewindPath
  split <;> simp only [unackedPath,length_unackedSendLog,length_rewindLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append] <;> omega

theorem priceFinish (a : Invocation) (z : Environment a) (best : Option Space) (eu : UnackedEvents) :
    cost charge (finishLog (c := children a z) CallLog.space CallLog.unacked a best eu) ≤
      160 + eu.length := by
  have pk := pricePick a z best
  have rwnd := priceRewind a z (probeSpace a best) eu
  have cnt := price_countLog a
  simp only [finishLog,postLog,length_focusLog,length_setFlagLog,length_appProbeLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append]
  omega

theorem priceProbe (a : Invocation) (z : Environment a) (ei eh ea : PeriodEvents)
    (eu : UnackedEvents) (te : TimerEvents) :
    cost charge (probePart a z ei eh ea eu te) ≤
      608 + ei.length + eh.length + ea.length + eu.length + te.length := by
  have scan := priceScan a z (schedule a) ei eh ea
  have final := priceFinish a z (earliest (schedule a)) eu
  simp only [probePart,probeLog,fullProbeLog,probeRearmLog,length_exitLog,length_probeSendTimerLog,priceAdd,priceSteps,priceCall,priceNil,charge,priceSpace,List.length_append]
  omega

end Quic.OnLossTimer.RISCV64

import Proofs.QuicRecordSentTimerDispatch
import Proofs.QuicRecordSentRISCV64TimerAdmit

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


structure TimerResult (h : TimerReady a s) (e : Loaded load a) (es : List PTOPeriod.Event) (t : RAMMachine) : Prop where
  witness : SetLossTimer.RFC9002.Registered.Witness (SetLossTimer.RFC9002.RISCV64.registered .linux) (timerCall h e) t es
  pc : t.regs.get? .PC = some (a.b.timerRet .linuxRV)
  abi : SetLossTimer.RFC9002.RISCV64.Abi (timerCall h e) t
  output : SetLossTimer.RFC9002.RISCV64.Output (timerCall h e) t (SetLossTimer.RFC9002.choose a.x.timer)
  bound : es.length ≤ 390

theorem TimerReady.checked (h : TimerReady a s) (e : Loaded load a) (cov : coverage) :
    ∃ es t, TimerResult h e es t ∧
      Route engine .linuxRV a.b (children a) [.timer es] s t := by
  have adm := h.enter_timer e
  have base : (timerCall h e).load.base = a.b.timer := e.located.timer.symm
  have ret : (timerCall h e).load.ret = a.b.timerRet .linuxRV := e.located.resume.symm
  have inputs : (SetLossTimer.RFC9002.RISCV64.registered .linux).inputs (timerCall h e) = a.x.timer := h.config e
  obtain ⟨t,es,w,raw,pc,abi,output,limit,unique⟩ :=
    timerDispatch (SetLossTimer.RFC9002.RISCV64.registered .linux) cov.2.2.2 (timerCall h e) adm _ _ base ret a.x inputs
  have bound : SetLossTimer.RFC9002.Registered.steps .linuxRV = 390 := by rfl
  exact ⟨es,t,⟨w,pc,abi,output,Nat.le_trans limit (Nat.le_of_eq bound)⟩,
    .call .timer h.pc raw
      ⟨cov,timerCall h e,rfl,rfl,rfl,inputs,adm,w⟩
      unique⟩

end Quic.RecordSent.RISCV64

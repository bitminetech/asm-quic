import Expected.QuicSetLossTimerRFCARM64AntiGate
import Proofs.QuicSetLossTimerRFCARM64FlightGate
import Proofs.QuicSetLossTimerRFCARM64PeerGate
import Proofs.QuicSetLossTimerRFCARM64Amplification

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (Event)

theorem antiGate : AntiGateExpected := by
  intro base s image running pc readFlight readRole readFlags readAck
  obtain ⟨u, appRun, appPC, uRunning, uMem, uSP, uRegs⟩ :=
    appFlightGate base s image running pc readFlight
  change u.pc = addr base (if s.mem.read64 (appFlightAddress s) = 0 then 81 else 107) at appPC
  by_cases empty : s.mem.read64 (appFlightAddress s) = 0
  · have atPeer : u.pc = addr base 81 := by simpa only [empty, if_true] using appPC
    have conn : ptr u 19 = ptr s 19 := uRegs 19 (by decide)
    have roleEq : serverAddress u = serverAddress s := by unfold serverAddress; rw [conn]
    have flagsEq : peerFlagsAddress u = peerFlagsAddress s := by unfold peerFlagsAddress; rw [conn]
    have ackEq : ackAddress u = ackAddress s := by unfold ackAddress; rw [conn]
    have unconfirmedEq : peerUnconfirmed u ↔ peerUnconfirmed s := by
      unfold peerUnconfirmed
      rw [uMem, roleEq, flagsEq]
    have roleRead : u.mem.canRead (serverAddress u) 8 = true := by
      rw [uMem, roleEq]
      exact readRole empty
    have flagsRead (client : u.mem.read64 (serverAddress u) = 0#64) :
        u.mem.canRead (peerFlagsAddress u) 8 = true := by
      rw [uMem, flagsEq]
      apply readFlags empty
      simpa only [uMem, roleEq] using client
    have ackRead (unconfirmed : peerUnconfirmed u) : u.mem.canRead (ackAddress u) 8 = true := by
      rw [uMem, ackEq]
      exact readAck empty (unconfirmedEq.mp unconfirmed)
    obtain ⟨t, peerRun, peerPC, tRunning, tMem, tSP, tRegs⟩ :=
      peerGate base u (uMem ▸ image) uRunning atPeer roleRead flagsRead ackRead
    refine ⟨t, ?_, ?_, tRunning, tMem.trans uMem, tSP.trans uSP, ?_⟩
    · simp only [antiGateTrace, empty, if_true]
      refine fetchedAppend appRun ?_
      simpa only [peerGateTrace, peerPrefix, uMem, unconfirmedEq, roleEq, flagsEq, ackEq] using peerRun
    · simpa only [antiEligible, empty, true_and, unconfirmedEq, uMem, ackEq] using peerPC
    · intro reg different
      exact (tRegs reg different).trans (uRegs reg different)
  · refine ⟨u, ?_, ?_, uRunning, uMem, uSP, uRegs⟩
    · simpa only [antiGateTrace, empty, if_false, List.append_nil] using appRun
    · simpa only [antiEligible, empty, if_false, false_and] using appPC

end Quic.SetLossTimer.RFC9002.ARM64

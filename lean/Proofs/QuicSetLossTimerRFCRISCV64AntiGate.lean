import Expected.QuicSetLossTimerRFCRISCV64AntiGate
import Proofs.QuicSetLossTimerRFCRISCV64AntiRole
import Proofs.QuicSetLossTimerRFCRISCV64AntiFlight
import Proofs.QuicSetLossTimerRFCRISCV64AntiAck
import Proofs.QuicSetLossTimerRFCRISCV64ProbeIteration

noncomputable section

namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriod (Word Event)

theorem anti_gate_equal : AntiGateExpected := by
  intro mapping base sp conn app previous i s pc spReg connReg indexReg prevReg appReg entry
  obtain ⟨flight, flightPC, flightSP, flightConn, flightIndex, flightPrevious, flightApp, flightMem⟩ :=
    anti_flight_equal mapping base app previous entry.flightStatus entry.flightMode s pc prevReg appReg
      entry.flight.1 entry.flight.2.1 entry.flight.2.2.1 entry.flight.2.2.2
  by_cases noFlightPath : previous ≠ unset ∨ (i.recovery.space .application).inFlight ≠ 0
  · have reject : ¬needsFallback i previous := fun h => noFlightPath.elim (fun p => p h.1) (fun q => q h.2.1)
    have take : previous ≠ unset ∨ mappedBytes mapping (app + 488) 8 ≠ 0 := by rwa [entry.flightVisible]
    rw [if_pos take] at flightPC
    refine ⟨_, ?_, ?_, flightSP.trans spReg, flightConn.trans connReg, flightIndex.trans indexReg,
      flightPrevious, flightApp, flightMem⟩
    · simpa only [antiGateTrace, if_pos noFlightPath, List.append_nil] using flight
    · simpa only [if_neg reject] using flightPC
  have unarmed : previous = unset := Classical.byContradiction (fun p => noFlightPath (.inl p))
  have noApp : (i.recovery.space .application).inFlight = 0 :=
    Classical.byContradiction (fun p => noFlightPath (.inr p))
  have fall : ¬ (previous ≠ unset ∨ mappedBytes mapping (app + 488) 8 ≠ 0) := by rwa [entry.flightVisible]
  rw [if_neg fall] at flightPC
  let roleGrant := entry.role _ unarmed noApp flight
  obtain ⟨peer, role, rolePC, roleSP, roleConn, rolePrevious, roleIndex, roleApp, roleMem⟩ :=
    anti_role_equal mapping base sp conn previous _ entry.roleStatus entry.flagsStatus entry.roleMode
      entry.flagsMode flightPC (flightSP.trans spReg) (flightConn.trans connReg) flightPrevious
      roleGrant.1 roleGrant.2.1 roleGrant.2.2.1 roleGrant.2.2.2.1 roleGrant.2.2.2.2
  rw [entry.roleVisible] at role
  have mask : (i.recovery.flags &&& (8 : Word) ≠ (0 : Word)) ↔ i.recovery.confirmed = true := by
    change (¬ (i.recovery.flags &&& 8#64 = 0#64)) ↔ i.recovery.flags.getLsbD 3 = true
    rw [confirmation_mask i.recovery.flags]
    cases i.recovery.flags.getLsbD 3 <;> decide
  simp only [entry.roleVisible, entry.flagsVisible, mask] at rolePC
  by_cases validated : i.recovery.role ≠ 0 ∨ i.recovery.confirmed = true
  · have reject : ¬needsFallback i previous := by
      intro h
      rcases validated with roleSet | confirmed
      · exact roleSet h.2.2.1
      · rw [h.2.2.2.1] at confirmed
        cases confirmed
    rw [if_pos validated] at rolePC
    refine ⟨peer, ?_, ?_, roleSP, roleConn, roleIndex.trans (flightIndex.trans indexReg),
      rolePrevious, roleApp.trans flightApp, roleMem.trans flightMem⟩
    · simpa only [antiGateTrace, if_neg noFlightPath, if_pos validated, List.append_nil] using flight.append role
    · simpa only [if_neg reject] using rolePC
  have client : i.recovery.role = 0 := Classical.byContradiction (fun h => validated (.inl h))
  have unconfirmed : i.recovery.confirmed = false := by
    cases h : i.recovery.confirmed
    · rfl
    · exact (validated (.inr h)).elim
  rw [if_neg validated] at rolePC
  let ackGrant := entry.ack _ peer unarmed noApp client unconfirmed flight role
  obtain ⟨ack, ackPC, ackSP, ackConn, ackIndex, ackPrevious, ackApp, ackMem⟩ :=
    anti_ack_equal mapping base conn entry.ackStatus entry.ackMode peer rolePC roleConn
      ackGrant.1 ackGrant.2.1 ackGrant.2.2
  refine ⟨_, ?_, ?_, ackSP.trans roleSP, ackConn,
    ackIndex.trans (roleIndex.trans (flightIndex.trans indexReg)), ackPrevious.trans rolePrevious,
    ackApp.trans (roleApp.trans flightApp), ackMem.trans (roleMem.trans flightMem)⟩
  · simpa only [antiGateTrace, if_neg noFlightPath, if_neg validated] using flight.append (role.append ack)
  · by_cases h : i.largestHandshakeAck = unset
    · have allowed : needsFallback i previous := ⟨unarmed, noApp, client, unconfirmed, h⟩
      have e : mappedBytes mapping (conn + 856) 8 = unset := entry.ackVisible.trans h
      have test : ¬ (mappedBytes mapping (conn + 856) 8 ≠ unset) := not_not_intro e
      rw [if_neg test] at ackPC
      simpa only [if_pos allowed] using ackPC
    · have reject : ¬needsFallback i previous := fun allow => h allow.2.2.2.2
      have test : mappedBytes mapping (conn + 856) 8 ≠ unset := fun e => h (entry.ackVisible.symm.trans e)
      rw [if_pos test] at ackPC
      simpa only [if_neg reject] using ackPC

end Quic.SetLossTimer.RFC9002.RISCV64

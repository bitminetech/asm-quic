import Expected.QuicSetLossTimerRFCARM64FlightGate
import Proofs.QuicSetLossTimerRFCARM64Fetch
import Proofs.QuicRd8ARM64

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (observe)
set_option maxRecDepth 4000

theorem appFlightGate : FlightGateExpected := by
  intro base s image running pc readable
  let flight := s.mem.read64 (ptr s 22 + spaceFlightOffset)
  let a := (s.writeReg64 (.gpr 9) flight).setPC (addr base 80)
  let t := a.setPC (addr base (if flight = 0 then 81 else 107))
  refine ⟨t, ?_, rfl, running, rfl, rfl, ?_⟩
  · refine fetchedAt ⟨79, by decide⟩ image running pc
      (i := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 488)) (by decide +kernel) ?_ (t := a) ?_ ?_
    · simp [observe, Quic.PTOPeriod.ARM64.observe, pc, ptr, spaceFlightOffset]
    · rw [show (program base).evalInst _ s = (Quic.Rd8.ARM64.program base).evalInst _ s from rfl]
      rw [Quic.Rd8.ARM64.wordLoad base s 9 22 488 readable]
      simp [a, flight, ptr, spaceFlightOffset, pc, State.writeReg64, State.advancePC,
        State.setPC, addr, BitVec.add_assoc]
    refine fetchedAt ⟨80, by decide⟩ image running rfl
      (i := .cbz .W64 true (.gpr 9) 108) (by decide +kernel) rfl (t := t) ?_ (.done _)
    by_cases empty : flight = 0#64 <;>
      simp [Program.evalInst, execInstWithSvc, State.readReg, empty, a, t,
        State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
        addr, BitVec.add_assoc] <;> rfl
  · intro reg different
    simp [t, a, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, different]

end Quic.SetLossTimer.RFC9002.ARM64

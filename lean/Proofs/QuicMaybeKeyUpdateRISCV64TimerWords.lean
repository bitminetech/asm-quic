import Proofs.QuicMaybeKeyUpdateRISCV64TimerEntry

namespace Quic.PhaseStart.RISCV64
open LeanRV64D
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxHeartbeats 500000
variable {p : Placement} {c : Call} {s : RAMMachine} {log : List Quic.PTOPeriodUncapped.Event}

theorem deadlineLocation (c : Call) : c.conn + previousUntilOffset ∈ writeLocations c := by
  simp [writeLocations]

theorem Runs.outputs (exec : Runs p c s log) (e : Entry p c) :
    let w := ptoInputs p c
    mappedBytes (view p s) (c.conn+phaseFirstOffset) 8 = nextPN p c ∧
    mappedBytes (view p s) (c.conn+previousUntilOffset) 8 =
      deadline (snapshot p c) w.smooth w.variance w.delay w.count := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,mem,_⟩ := exec
  have first : mappedBytes (view p (prefixMemory p c)) (c.conn+phaseFirstOffset) 8 = nextPN p c := by
    unfold prefixMemory
    exact mappedWrite p c e _ _ _ (firstLoc c)
  have middle : mappedBytes (view p (throughCallMemory p c)) (c.conn+phaseFirstOffset) 8 = nextPN p c := by
    unfold throughCallMemory
    split
    · exact (mappedWriteOther p c e _ _ _ _ (stackLoc c 4 (by decide)) (firstLoc c)
        (Ne.symm (connStackDiff p c e 2024 4 (by decide) (by decide)))).trans first
    · exact first
  have diff : c.conn+previousUntilOffset ≠ c.conn+phaseFirstOffset := by
    unfold previousUntilOffset phaseFirstOffset
    bv_omega
  let w := ptoInputs p c
  let z := deadline (snapshot p c) w.smooth w.variance w.delay w.count
  change s.mem = (patchWord (throughCallMemory p c) (p.physical (c.conn+previousUntilOffset)) z).mem at mem
  constructor
  · exact (mappedMemEq p _ _ _ mem).trans
      ((mappedWriteOther p c e (throughCallMemory p c) _ _ z (deadlineLocation c) (firstLoc c) diff).trans middle)
  · exact (mappedMemEq p _ _ _ mem).trans (mappedWrite p c e (throughCallMemory p c) _ z (deadlineLocation c))

end Quic.PhaseStart.RISCV64

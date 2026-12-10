import Expected.QuicHpMaskARM64Output
import Expected.QuicHpMaskARM64ReturnReplay

namespace Quic.HpMask.ARM64
open Arm64

def finish (s : State) : State := restore (commitMask s)

/-- The architectural CTR exit projection used to connect the linked callee's
  contract to the state at the wrapper's first instruction after its BL. -/
def projectsExit (exit : CtrExit) (s : State) : Prop :=
  s.pc = exit.pc ∧ s.sp = exit.sp ∧ s.readReg64 .x0 = exit.status ∧
    memoryBytes s.mem = exit.read

def FinishExpected : Prop :=
  ∀ profile slide base code exec entry trace exit key sample s,
    CtrGuarantee profile slide code exec →
    CtrReady profile slide entry → exec entry trace exit →
    readBlock entry.read entry.call.key.address = key →
    readBlock entry.read entry.call.counter.address = sample →
    readBlock entry.read (entry.call.input.address + 24) = Vector.replicate 16 0 →
    projectsExit exit s → s.sp + 64#64 = entry.call.output.address + 24 →
    s.status = .Running → MaskTailLoaded s → copyReady s →
    RestoreReady (commitMask s) → RestoreLoaded profile (commitMask s) →
    Steps (program profile base) s (finish s) ∧
      (finish s).readReg64 .x0 = 0#64 ∧ (finish s).status = .Running ∧
      readBlock (memoryBytes (finish s).mem) (s.readReg64 (.gpr 20)) = block key sample

end Quic.HpMask.ARM64

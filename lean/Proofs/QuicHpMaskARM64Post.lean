import Expected.QuicHpMaskARM64Post
import Proofs.QuicHpMaskARM64Output
import Proofs.QuicHpMaskARM64ReturnReplay
import Proofs.QuicHpMaskComposition

namespace Quic.HpMask.ARM64
open Arm64

private theorem steps_trans {p : Program} {a b c : State} (first : Steps p a b)
    (second : Steps p b c) : Steps p a c := by
  induction first with
  | refl => exact second
  | step step _ ih => exact Steps.step step (ih second)

theorem finish_after_ctr : FinishExpected := by
  intro profile slide base code exec entry trace exit key sample s
    guarantee ctrReady ran keyBytes counterBytes inputBytes projection outputPtr
    running loaded copyGrants returnGrants returnLoaded
  obtain ⟨ctrStatus, aes⟩ := ctr_mask profile slide code exec entry trace exit key sample
    guarantee ctrReady ran keyBytes counterBytes inputBytes
  obtain ⟨_, _, machineStatus, memory⟩ := projection
  have success : s.readReg64 .x0 = 0#64 := machineStatus.trans ctrStatus
  have committed := commit_mask s (fun _ => copyGrants)
  have runningAfter : (commitMask s).status = .Running := committed.2.2.1.trans running
  have first := maskTailReplay profile base s running loaded (fun _ => copyGrants)
  have second := restore_replay profile base (commitMask s) runningAfter returnGrants returnLoaded
  obtain ⟨restoredMem, restoredStatus, _, _, restoredX0, _, _, _⟩ :=
    restore_effect (commitMask s) returnGrants
  refine ⟨steps_trans first second, restoredX0.trans (committed.2.2.2.1.trans success),
    restoredStatus.trans runningAfter, ?_⟩
  change readBlock (memoryBytes (restore (commitMask s)).mem) (s.readReg64 (.gpr 20)) = _
  rw [restoredMem]
  calc
    _ = readBlock (memoryBytes s.mem) (s.sp + 64#64) := copy_block_bytes s copyGrants success
    _ = _ := by rw [memory, outputPtr]; exact aes

end Quic.HpMask.ARM64

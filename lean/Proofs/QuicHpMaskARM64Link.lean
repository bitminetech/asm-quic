import Expected.QuicHpMaskARM64Link

namespace Quic.HpMask.ARM64
open Arm64

theorem linked_call : LinkedCallExpected := by
  intro profile slide s supported running pc aligned executable word
  have displacement :
      Arm64.decode (callWord profile) = some (.bl (profile.ctr - (profile.wrapper + 108#64))) := by
    rcases supported with rfl | rfl | rfl <;> decide
  have fetch :
      (program profile (slide + profile.wrapper)).fetchMem s.mem s.pc =
        some (.bl (profile.ctr - (profile.wrapper + 108#64))) := by
    simp [program, Program.fetchMem, Program.ofWords, Program.externAt?, Program.hookAtOff?,
      aligned, executable, word, displacement]
  have target : s.pc + (profile.ctr - (profile.wrapper + 108#64)) = slide + profile.ctr := by
    rw [pc, BitVec.add_assoc slide, BitVec.add_assoc slide, BitVec.add_comm (profile.wrapper + 108#64),
      BitVec.sub_add_cancel]
  have runs := Step.exec (prog := program profile (slide + profile.wrapper)) running fetch
  change Step _ s ((s.writeReg64 .lr (s.pc + 4#64)).setPC
    (s.pc + (profile.ctr - (profile.wrapper + 108#64)))) at runs
  simpa [target, callState] using runs

end Quic.HpMask.ARM64

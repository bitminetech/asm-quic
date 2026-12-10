import Expected.QuicHpMaskARM64

namespace Quic.HpMask.ARM64
open Arm64

def callState (s : State) (target : Address) : State :=
  (s.writeReg64 .lr (s.pc + 4#64)).setPC target

def LinkedCallExpected : Prop :=
  ∀ profile slide s,
    (profile = .linuxArm64 ∨ profile = .macosArm64 ∨ profile = .windowsArm64) →
    s.status = .Running → s.pc = slide + profile.wrapper + 108#64 →
    s.pc.toNat % 4 = 0 →
    s.mem.canExec s.pc 4 = true →
    s.mem.read32 s.pc = callWord profile →
    Step (program profile (slide + profile.wrapper)) s (callState s (slide + profile.ctr))

end Quic.HpMask.ARM64

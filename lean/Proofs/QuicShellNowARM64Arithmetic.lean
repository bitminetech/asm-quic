import Proofs.QuicShellNowArithmetic
import Arm64.Trusted.ISA.Semantics

namespace Quic.ShellNow

theorem armDivide {r : Reading} (h : Valid r) :
    let seconds := r.ticks / r.frequency
    let remaining := r.ticks - seconds * r.frequency
    seconds * 1000000 + (remaining * 1000000) / r.frequency = result r :=
  splitMachine h

end Quic.ShellNow

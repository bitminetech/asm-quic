import Expected.QuicV3X86_64Targets
import Proofs.QuicV3X86_64Store

namespace Quic.V3.X86_64

variable {os : OS}

def simulation (c : Call os) : Simulation (model os) c (blocks c.d.a) where
  ready := Ready c
  copying := Copying c
  refl := Route.done
  append := Route.append
  progress := progress
  start := start c
  empty := empty
  short := shortRun
  lead := lead
  more := more
  store := store
  finish := finish

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (model os)) :=
  certify (model os) blocks simulation

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.V3.X86_64

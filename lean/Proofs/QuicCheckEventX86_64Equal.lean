import Expected.QuicCheckEventX86_64Targets
import Proofs.QuicCheckEventX86_64End

namespace Quic.CheckEvent.X86_64

variable {os : OS}

def simulation (c : Call os) : Simulation (model os) c (blocks c.d.a) where
  atPoint := At c
  append := Route.append
  progress := progress
  enter := enter c
  finish := finishAll
  room := checkRoom c
  size := checkSize c
  aligned := checkAligned c
  fits := checkFits c
  k1 := checkK1 c
  k2 := checkK2 c
  k3 := checkK3 c
  k4 := checkK4 c
  k5 := checkK5 c
  k6 := checkK6 c
  k7 := checkK7 c
  datagram := checkDatagram c
  count := checkCount c
  payload := checkPayload c
  dial := checkDial c
  peer := checkPeer c
  openSize := checkOpenSize c
  write := checkWrite c
  length := checkLength c
  closeSize := checkCloseSize c
  code := checkCode c
  badCode := checkBadCode c

theorem equal (os : OS) : Quic.Baseline.Equal (requirements (model os)) :=
  certify (model os) blocks simulation

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.CheckEvent.X86_64

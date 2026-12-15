import Expected.QuicCheckEventRISCV64Targets
import Proofs.QuicCheckEventRISCV64End

namespace Quic.CheckEvent.RVBody

noncomputable section

def simulation (c : Call) : Simulation model c (blocks c.g.d.a) where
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

theorem equal : Quic.Baseline.Equal (requirements model) :=
  certify model blocks simulation

end

theorem linux_equal : LinuxExpected := equal

end Quic.CheckEvent.RVBody

import Expected.QuicV3RISCV64Targets
import Proofs.QuicV3RISCV64Store

namespace Quic.V3.RVBody

noncomputable section

def simulation (c : Call) : Simulation model c (blocks c.g.d.a) where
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

theorem equal : Quic.Baseline.Equal (requirements model) :=
  certify model blocks simulation

end

theorem linux_equal : LinuxExpected := equal

end Quic.V3.RVBody

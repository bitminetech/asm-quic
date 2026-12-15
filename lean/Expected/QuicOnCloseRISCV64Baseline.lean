import Expected.QuicOnCloseBaseline
import Expected.QuicOnCloseRISCV64World

noncomputable section
namespace Quic.OnClose.RVBody
open Quic.RISCV64.LinuxRAM

def model : Model .linuxRV where
  State := RAMMachine
  Call := Invocation
  data := fun c => c.parent.g.d
  initial := fun c => c.parent.g.s
  advance := fun c => advance c.parent.g.d
  stop := fun c t => t.regs.get? .PC = some c.parent.g.d.ret
  atClose := fun c t => t.regs.get? .PC = some c.parent.g.d.close.base
  status := fun t => t.regs.get? .x10
  read := fun c t a => t.mem[(c.parent.g.physical a).toNat]?
  abi := fun c => ABI c.parent
  frame := fun c => Frame c.parent
  child := lookup
  close := ConnClose.RISCV64.model
  enter := fun c => enter c.parent
  leave := (·.machine)
  route := fun c => Route c.parent

end Quic.OnClose.RVBody

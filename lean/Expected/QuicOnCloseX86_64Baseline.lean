import Expected.QuicOnCloseBaseline
import Expected.QuicOnCloseX86_64World

namespace Quic.OnClose.X86_64
open X86

def model (os : OS) : Model os.profile where
  State := Cpu
  Call := Invocation os
  data := fun c => c.parent.d
  initial := fun c => c.parent.s
  advance := fun c => advance c.parent.d
  stop := fun c t => t.rip = c.parent.d.ret
  atClose := fun c t => t.rip = c.parent.d.close.base
  status := fun t => some t.regs.rax
  read := fun _ t a => some (t.mem.read a)
  abi := fun c => ABI c.parent
  frame := fun c => Frame c.parent
  child := lookup os
  close := ConnClose.X86_64.model (Linked.profile os.profile)
  enter := fun c => enter c.parent
  leave := (·.machine)
  route := fun c => Route c.parent

end Quic.OnClose.X86_64

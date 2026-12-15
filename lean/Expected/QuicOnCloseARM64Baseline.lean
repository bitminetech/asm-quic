import Expected.QuicOnCloseBaseline
import Expected.QuicOnCloseARM64World

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Lookup.ARM64 (reg)

def model (os : OS) : Model os.profile where
  State := State
  Call := Invocation os
  data := fun c => c.parent.d
  initial := fun c => c.parent.s
  advance := fun _ => advance
  stop := fun c t => t.pc = c.parent.d.ret
  atClose := fun c t => t.pc = c.parent.d.close.base
  status := fun t => some (reg t 0)
  read := fun _ t a => some (t.mem.read8 a)
  abi := fun c => ABI c.parent
  frame := fun c => Frame c.parent
  child := lookup os
  close := ConnClose.ARM64.model (Linked.profile os.profile)
  enter := fun _ s => s
  leave := id
  route := fun c => Route c.parent

end Quic.OnClose.ARM64

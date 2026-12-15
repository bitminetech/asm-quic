import Expected.QuicSetLossTimerRFCPath
import Expected.QuicSetLossTimerRFCARM64Observed

namespace Quic.SetLossTimer.RFC9002.ARM64
open Arm64

def plainProgram : Program := Program.ofWords 0 []
def advance (s : State) : Option State := do
  let i ← plainProgram.fetchMem s.mem s.pc
  return plainProgram.evalInst i s

def Until (ret : Word) := Prefix advance (fun s => s.pc = ret)

end Quic.SetLossTimer.RFC9002.ARM64

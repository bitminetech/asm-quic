import Expected.QuicSetLossTimerRFCPath
import Expected.QuicSetLossTimerRFCX86_64Schedule

namespace Quic.SetLossTimer.RFC9002.X86_64
open X86

def advance (base : Val) (s : Cpu) : Option Cpu := do
  let i ← if (s.rip - base).toNat < 512 then fetch base s
          else if (s.rip - spaceBase base).toNat < 64 then Quic.Space.X86_64.fetch (spaceBase base) s
          else Quic.PTOPeriodUncapped.X86_64.fetchFull (ptoBase base) s
  return step i s

def Until (base ret : Val) := Prefix (advance base) (fun s => s.rip = ret)

end Quic.SetLossTimer.RFC9002.X86_64

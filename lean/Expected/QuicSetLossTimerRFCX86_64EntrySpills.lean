import Expected.QuicSetLossTimerRFCX86_64EntryScan

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86

def entrySpills (s : Cpu) : Mem :=
  ((prologueStores s).foldl (fun m (a, v) => m.writeSize .q a v) s.mem).writeSize .q
    (s.regs.rsp - 56 + 16) s.regs.rsi

end Quic.SetLossTimer.RFC9002.X86_64

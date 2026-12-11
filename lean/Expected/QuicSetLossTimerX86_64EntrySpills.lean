import Expected.QuicSetLossTimerX86_64EntryScan

namespace Quic.SetLossTimer.X86_64

open X86

def entrySpills (s : Cpu) : Mem :=
  ((prologueStores s).foldl (fun m (a, v) => m.writeSize .q a v) s.mem).writeSize .q
    (s.regs.rsp - 56 + 16) s.regs.rsi

end Quic.SetLossTimer.X86_64

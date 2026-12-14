import Expected.QuicSetLossTimerRFCX86_64LossIteration

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86

def lookupWrites (base : Val) (probe : Bool) (s : Cpu) : List (Val × Val) :=
  [(s.regs.rsp, s.regs.rbp), (s.regs.rsp - 8, lookupAt base probe 21),
   (s.regs.rsp + 8, Quic.Space.Registered.result s.regs.rbp)]

def lookupMemory (base : Val) (probe : Bool) (s : Cpu) : Mem :=
  (lookupWrites base probe s).foldl (fun m (p, v) => m.writeSize .q p v) s.mem

end Quic.SetLossTimer.RFC9002.X86_64

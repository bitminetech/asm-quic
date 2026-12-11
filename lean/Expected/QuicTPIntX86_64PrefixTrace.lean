import Expected.QuicTPIntX86_64CopyTrace

namespace Quic.TPInt.X86_64
open X86

def prefixEvents (base : Val) (s : Cpu) : List Observation :=
  [.fetch (address base 0), .write (s.regs.rsp-8) 8,
   .fetch (address base 1), .write (s.regs.rsp-16) 8,
   .fetch (address base 2), .write (s.regs.rsp-24) 8,
   .fetch (address base 4), .write (s.regs.rsp-32) 8,
   .fetch (address base 6), .write (s.regs.rsp-40) 8,
   .fetch (address base 8), .write (s.regs.rsp-48) 8,
   .fetch (address base 10),
   .fetch (address base 14), .read s.regs.rdi 8,
   .fetch (address base 17), .read s.regs.rsi 8,
   .fetch (address base 20), .read s.regs.rdx 8,
   .fetch (address base 23), .fetch (address base 26), .fetch (address base 29),
   .fetch (address base 34), .write (stackBase s) 8]

def PrefixTraceExpected : Prop :=
  ∀ base s, PrefixEntry base s → ∃ t,
    Fetched base s (prefixPCs base) t ∧ AddressFetched base s (prefixEvents base s) t

end Quic.TPInt.X86_64

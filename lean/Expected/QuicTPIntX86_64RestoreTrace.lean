import Expected.QuicTPIntX86_64CopyTrace
import Expected.QuicTPIntX86_64Restore

namespace Quic.TPInt.X86_64
open X86

def restoreEvents (base sp continuation : Val) : List Observation :=
  [.fetch (address base 303),
   .fetch (address base 307), .read (sp+104) 8,
   .fetch (address base 309), .read (sp+112) 8,
   .fetch (address base 311), .read (sp+120) 8,
   .fetch (address base 313), .read (sp+128) 8,
   .fetch (address base 315), .read (sp+136) 8,
   .fetch (address base 316), .read (sp+144) 8,
   .fetch (address base 317), .read (sp+152) 8, .returnTo continuation]

def RestoreTraceExpected : Prop :=
  ∀ (base : Val) (s : Cpu) (continuation : Val),
    s.rip = address base 303 → s.ms = none → memoryImage base s.mem = bytes →
    s.mem.readSize .q (s.regs.rsp+152) = continuation → canonical continuation = true →
    ∃ t, Fetched base s (restorePCs base) t ∧
      AddressFetched base s (restoreEvents base s.regs.rsp continuation) t

end Quic.TPInt.X86_64

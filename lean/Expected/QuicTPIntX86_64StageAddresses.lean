import Expected.QuicTPIntX86_64CopyTrace
import Expected.QuicTPIntX86_64CopySetup

namespace Quic.TPInt.X86_64
open X86

def writerSetupEvents (base : Val) (stage : Fin 3) (sp : Val) : List Observation :=
  let pc := fun n => address base (writerSetupOffset stage+n)
  [.fetch (pc 0), .write (sp+64) 8,
   .fetch (pc 5), .write (sp+72) 8,
   .fetch (pc 14), .write (sp+96) 8,
   .fetch (pc 19), .fetch (pc 24), .fetch (pc 29), .fetch (pc 34),
   .write (sp-8) 8]

def copySetupEvents (base : Val) (stage : Fin 3) (sp : Val) : List Observation :=
  let pc := fun n => address base (writerSetupOffset stage+n)
  [.fetch (pc 39), .fetch (pc 41), .fetch (pc 45), .read (sp+96) 8,
   .fetch (pc 50), .fetch (pc 55), .read (sp+80) 8, .fetch (pc 60)]

def WriterSetupTraceExpected : Prop :=
  ∀ (base : Val) (stage : Fin 3) (s : Cpu),
    s.rip = address base (writerSetupOffset stage) →
    s.ms = none →
    memoryImage base s.mem = bytes →
    apart base 318 (s.regs.rsp - 8) 112 →
    canonical (writerBase base) = true →
    ∃ t, Fetched base s (writerSetupPCs base stage) t ∧
      AddressFetched base s (writerSetupEvents base stage s.regs.rsp) t

def CopySetupTraceExpected : Prop :=
  ∀ (base : Val) (stage : Fin 3) (s : Cpu),
    s.rip = address base (writerSetupOffset stage+39) →
    s.ms = none →
    memoryImage base s.mem = bytes →
    s.regs.rax = 0 →
    canonical (address base (writerSetupOffset stage+45)) = true →
    ∃ t, Fetched base s (copySetupPCs base stage) t ∧
      AddressFetched base s (copySetupEvents base stage s.regs.rsp) t

end Quic.TPInt.X86_64

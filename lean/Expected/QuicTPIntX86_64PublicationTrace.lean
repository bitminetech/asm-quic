import Expected.QuicTPIntX86_64CopyTrace
import Expected.QuicTPIntX86_64Finish

namespace Quic.TPInt.X86_64
open X86

def capacityEvents (base : Val) : List Observation :=
  (capacityPCs base).map Quic.Vput.X86_64.Observation.fetch

def publicationEvents (base dst : Val) : List Observation :=
  [.fetch (address base 286), .write dst 8, .fetch (address base 289), .fetch (address base 293)]

def suffixEvents (base : Val) : List Observation :=
  [.fetch (address base 298), .fetch (address base 301)]

def CapacityTraceExpected : Prop :=
  ∀ base s, s.rip = address base 262 → s.ms = none →
    memoryImage base s.mem = bytes → canonical (address base 303) = true →
    ∃ t, Fetched base s (capacityPCs base) t ∧ AddressFetched base s (capacityEvents base) t

def PublicationTraceExpected : Prop :=
  (∀ (base : Val) (s : Cpu), s.rip = address base 286 → s.ms = none →
    memoryImage base s.mem = bytes → apart base 318 s.regs.r15 8 →
    AddressFetched base s (publicationEvents base s.regs.r15)
      {s with
        mem := s.mem.writeSize .q s.regs.r15 s.regs.rdx
        regs := {s.regs with rdi := s.regs.r15+8, rcx := s.regs.rdx}
        rip := address base 296}) ∧
  (∀ (base : Val) (s : Cpu), s.rip = address base 298 → s.ms = none →
    memoryImage base s.mem = bytes →
    ∃ t, Fetched base s [address base 298,address base 301] t ∧ AddressFetched base s (suffixEvents base) t)

end Quic.TPInt.X86_64

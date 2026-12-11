import Expected.QuicTPIntX86_64CopyTrace
import Expected.QuicTPIntX86_64Bridge

namespace Quic.TPInt.X86_64
open X86

def bridgeEvents (base : Val) (stage : Fin 3) (sp : Val) : List Observation :=
  if stage = 0 then [.fetch (address base 39), .fetch (address base 42)]
  else if stage = 1 then
    [.fetch (address base 112), .fetch (address base 115), .fetch (address base 118), .read (sp+56) 8]
  else [.fetch (address base 188), .fetch (address base 191), .fetch (address base 194)]

def BridgeTraceExpected : Prop :=
  ∀ (base : Val) (stage : Fin 3) (s : Cpu),
    s.rip = address base (beforeWriter stage) →
    s.ms = none → memoryImage base s.mem = bytes →
    AddressFetched base s (bridgeEvents base stage s.regs.rsp)
      {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s}

end Quic.TPInt.X86_64

import Expected.QuicTPIntX86_64WriterSetup

namespace Quic.TPInt.X86_64

open X86

def beforeWriter : Fin 3 → Nat
  | 0 => 39
  | 1 => 112
  | _ => 188

def bridgePCs (base : Val) (stage : Fin 3) : List Val :=
  (if stage = 0 then [39,42] else if stage = 1 then [112,115,118] else [188,191,194]).map (address base)

def bridgeRegs (stage : Fin 3) (s : Cpu) : Regs :=
  if stage = 0 then
    {s.regs with rdi := s.regs.rsp+32, rsi := s.regs.r13}
  else
    {s.regs with rax := s.regs.rdi, rsi := if stage = 1 then s.mem.readSize .q (s.regs.rsp+56) else s.regs.r12}

def BridgeExpected : Prop :=
  ∀ (base : Val) (stage : Fin 3) (s : Cpu),
    s.rip = address base (beforeWriter stage) →
    s.ms = none →
    memoryImage base s.mem = bytes →
    Fetched base s (bridgePCs base stage)
      {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s}

end Quic.TPInt.X86_64

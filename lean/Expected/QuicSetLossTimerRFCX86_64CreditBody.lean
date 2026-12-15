import Expected.QuicSetLossTimerRFCX86_64CreditPrefix
import Requirements.QuicSetLossTimerRFC9002

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def creditRead (s : Cpu) : Val := s.mem.readSize .q (s.regs.rbx + receiveOffset)
def creditSent (s : Cpu) : Val := s.mem.readSize .q (s.regs.rbx + transmitOffset)

def creditBodyTrace (base : Val) (s : Cpu) : List Event :=
  [(base + 116, some (s.regs.rbx + receiveOffset, 8), none),
   (base + 123, none, none), (base + 128, none, none),
   (base + 131, some (s.regs.rbx + transmitOffset, 8), none),
   (base + 138, none, none), (base + 141, none, none), (base + 148, none, none),
   (base + 152, none, none), (base + 155, none, none), (base + 158, none, none)]

def CreditBodyExpected : Prop :=
  ∀ base s, s.ms = none → s.rip = base + 116 → memoryImage base s.mem = image →
    canonical (base + 422) = true →
    ∃ t, Fetched base s (creditBodyTrace base s) t ∧ t.ms = none ∧
      t.rip = base + (if 3 * (creditRead s).toNat < (creditSent s).toNat + datagramSize then 422 else 164) ∧
      t.mem = s.mem ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64

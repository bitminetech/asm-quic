import Expected.QuicSetLossTimerRFCX86_64CreditBody

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def creditBlocked (s : Cpu) : Prop :=
  needsCredit s ∧ 3 * (creditRead s).toNat < (creditSent s).toNat + datagramSize

instance (s : Cpu) : Decidable (creditBlocked s) := by unfold creditBlocked; infer_instance

def amplificationTrace (base : Val) (s : Cpu) : List Event :=
  creditPrefixTrace base s ++ if needsCredit s then creditBodyTrace base s else []

def AmplificationExpected : Prop :=
  ∀ base s, s.ms = none → s.rip = base + 99 → memoryImage base s.mem = image →
    canonical (base + 164) = true → canonical (base + 422) = true →
    ∃ t, Fetched base s (amplificationTrace base s) t ∧ t.ms = none ∧
      t.rip = base + (if creditBlocked s then 422 else 164) ∧
      t.mem = s.mem ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64

import Expected.QuicSetLossTimerRFCX86_64AntiGate

namespace Quic.SetLossTimer.RFC9002.X86_64

open X86
open Quic.PTOPeriod (Event)

def needsCredit (s : Cpu) : Prop :=
  s.mem.readSize .q (s.regs.rbx + 16) ≠ 0#64 ∧
  (s.mem.readSize .q (s.regs.rbx + 72) &&& 32#64) = 0#64

instance (s : Cpu) : Decidable (needsCredit s) := by unfold needsCredit; infer_instance

def creditPrefixTrace (base : Val) (s : Cpu) : List Event :=
  [(base + 99, some (s.regs.rbx + 16, 8), none), (base + 104, none, none)] ++
    if s.mem.readSize .q (s.regs.rbx + 16) = 0#64 then []
    else [(base + 106, some (s.regs.rbx + 72, 8), none), (base + 114, none, none)]

def CreditPrefixExpected : Prop :=
  ∀ base s, s.ms = none → s.rip = base + 99 →
    memoryImage base s.mem = image → canonical (base + 164) = true →
    ∃ t, Fetched base s (creditPrefixTrace base s) t ∧
      t.rip = base + (if needsCredit s then 116 else 164) ∧ t.ms = none ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧
      Quic.PTOPeriod.X86_64.ambient t = Quic.PTOPeriod.X86_64.ambient s

end Quic.SetLossTimer.RFC9002.X86_64

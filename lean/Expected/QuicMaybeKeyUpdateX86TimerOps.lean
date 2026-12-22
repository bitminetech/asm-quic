import Expected.QuicMaybeKeyUpdateX86Resources

namespace Quic.PhaseStart.X86_64
open X86
open Quic.PTOPeriodUncapped (Event)

def Runs (base : Word) (entry final : Cpu) (log : List Event) : Prop :=
  ∃ initial resumed, LeafArgs entry initial ∧
    Fetched base entry (prefixTrace base entry) initial ∧
    Quic.PTOPeriodUncapped.X86_64.FetchedFull (ptoBase base) initial
      (Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) initial) resumed ∧
    Fetched base resumed (suffixTrace base entry) final ∧
    log = prefixTrace base entry ++ Quic.PTOPeriodUncapped.X86_64.fullTrace (ptoBase base) initial ++
      suffixTrace base entry ∧ log.length ≤ 59 ∧
    final.rip = entry.mem.readSize .q entry.regs.rsp ∧ final.regs.rsp = entry.regs.rsp + 8 ∧
    final.ms = none ∧ final.regs.rax = 0 ∧
    Quic.PTOPeriodUncapped.X86_64.nonvolatile final = Quic.PTOPeriodUncapped.X86_64.nonvolatile entry ∧
    Quic.PTOPeriodUncapped.X86_64.ambient final = Quic.PTOPeriodUncapped.X86_64.ambient entry ∧
    final.mem = expectedMemory base entry

end Quic.PhaseStart.X86_64

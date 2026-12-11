import Expected.QuicSetLossTimerRISCV64Execution

noncomputable section

namespace Quic.SetLossTimer.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriod (Word Event)

inductive LinkedFetched (base : Word) : RAMMachine → List Event → RAMMachine → Prop where
  | timer : Fetched base s events t → LinkedFetched base s events t
  | space (load : Quic.Put24.Contract.Load .linuxRV) (s t : Quic.Space.RISCV64.State) :
      Quic.Space.RISCV64.registered.fetched load s events t → LinkedFetched base s.machine events t.machine
  | period : Quic.PTOPeriod.RISCV64.FetchedFull (base - BitVec.ofNat 64 Artifact.periodDistance) s events t →
      LinkedFetched base s events t
  | append : LinkedFetched base s a t → LinkedFetched base t b u →
      LinkedFetched base s (a ++ b) u

def TimerTraceExpected : Prop :=
  ∀ (base stack conn clock : Word) (r : Recovery) (s : RAMMachine),
    s.regs.get? .PC = some base →
    s.regs.get? .x2 = some stack → s.regs.get? .x10 = some conn → s.regs.get? .x11 = some clock →
    ExecutionAccess base stack conn clock r s →
    ∃ t body, LinkedFetched base s
        ((entryTrace base (stack - 64) ++ body) ++ finishTrace base conn (stack - 64)) t ∧
      (entryTrace base (stack - 64) ++ body ++ finishTrace base conn (stack - 64)).length ≤ 360 ∧
      t.regs.get? .PC = s.regs.get? .x1 ∧ t.regs.get? .x10 = some (reference r).1

end Quic.SetLossTimer.RISCV64

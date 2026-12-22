import Expected.QuicMaybeKeyUpdateARM64Resources

namespace Quic.PhaseStart.ARM64
open Arm64
open Quic.PTOPeriodUncapped.ARM64 (ptr)

def Runs (base : Word) (entry final : State) (log : List Event) : Prop :=
  ∃ initial resumed, ptr initial 0 = ptr entry 0 ∧ ptr initial 1 = stackBase entry + 32 ∧
      PreparedPrefix base entry initial ∧
      Quic.PTOPeriodUncapped.ARM64.Fetched (Quic.PTOPeriodUncapped.ARM64.program (ptoBase base))
        initial (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial) resumed ∧
      Fetched (program base) resumed (suffixTrace base entry) final ∧
      final.pc = ptr entry 30 ∧ final.sp = entry.sp ∧ final.status = .Running ∧
      ptr final 0 = 0 ∧ ptr final 29 = ptr entry 29 ∧ ptr final 30 = ptr entry 30 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat < 29 → ptr final r = ptr entry r) ∧
      Quic.PTOPeriodUncapped.ARM64.ambient final = Quic.PTOPeriodUncapped.ARM64.ambient entry ∧
      final.mem = expectedMemory entry ∧
      log = (prefixTrace base entry ++ (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial).map embed ++
        suffixTrace base entry) ∧ log.length ≤ 59

end Quic.PhaseStart.ARM64

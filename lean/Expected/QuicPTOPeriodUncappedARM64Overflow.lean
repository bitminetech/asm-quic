import Expected.QuicPTOPeriodUncappedARM64Success

namespace Quic.PTOPeriodUncapped.ARM64
open Arm64

/-- The public instruction and memory schedule ending at the first arithmetic overflow. -/
def overflowTrace (base : Word) (s : State) : List Event :=
  let w := inputs s
  let spread := basePeriod w.variance
  let smooth := spread + w.smooth
  let total := smooth + if w.space = 2 then w.delay else 0
  let headEvents := [(addr base 0, some (ptr s 1, 8), none), eventAt base 1, eventAt base 2,
    (addr base 3, some (ptr s 0 + varianceOffset, 8), none), eventAt base 4, eventAt base 5]
  let longer := headEvents ++ [eventAt base 6, eventAt base 7, eventAt base 8, eventAt base 9,
    (addr base 10, some (ptr s 0 + smoothOffset, 8), none)]
  let exit := [eventAt base 29, eventAt base 30]
  if w.variance >>> (62 : Nat) ≠ 0 then headEvents ++ exit
  else if smooth.toNat < spread.toNat then longer ++ [eventAt base 11, eventAt base 12] ++ exit
  else if total.toNat < smooth.toNat then longer ++ routeTrace base s ++ exit
  else longer ++ routeTrace base s ++
    ((addr base 18, some (ptr s 0 + countOffset, 8), none) ::
     ((if 64 ≤ backoff w.count then [19, 20, 21] else [19, 20, 21, 22, 23, 24, 25]).map
       (eventAt base)) ++ exit)

/-- Exact fetched execution for every valid space rejected for arithmetic overflow. -/
def ExpectedOverflow : Prop :=
  ∀ base s, Entry base s → (inputs s).space.toNat ≤ 2 → result (inputs s) = (2, none) →
    ∃ t, Fetched (program base) s (overflowTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (overflowTrace base s).length ≤ 29

end Quic.PTOPeriodUncapped.ARM64

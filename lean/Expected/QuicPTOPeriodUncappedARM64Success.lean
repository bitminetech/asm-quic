import Models.QuicPTOPeriodUncappedARM64

namespace Quic.PTOPeriodUncapped.ARM64
open Arm64

def eventAt (base : Word) (i : Nat) : Event := (addr base i, none, none)

def routeTrace (base : Word) (s : State) : List Event :=
  [eventAt base 11, eventAt base 12, eventAt base 13, eventAt base 14] ++
    if (inputs s).space = 2 then
      [(addr base 15, some (ptr s 0 + delayOffset, 8), none), eventAt base 16, eventAt base 17]
    else []

def successTrace (base : Word) (s : State) : List Event :=
  [(addr base 0, some (ptr s 1, 8), none), eventAt base 1, eventAt base 2,
   (addr base 3, some (ptr s 0 + varianceOffset, 8), none),
   eventAt base 4, eventAt base 5, eventAt base 6, eventAt base 7, eventAt base 8,
   eventAt base 9, (addr base 10, some (ptr s 0 + smoothOffset, 8), none)] ++
  routeTrace base s ++
  ((addr base 18, some (ptr s 0 + countOffset, 8), none) ::
    ([19, 20, 21, 22, 23, 24, 25].map (eventAt base)) ++
    [(addr base 26, none, some (ptr s 2, 8)), eventAt base 27, eventAt base 28])

/-- Exact fetched execution for every call whose reference status succeeds. -/
def ExpectedSuccess : Prop :=
  ∀ base s, Entry base s → ∀ v, result (inputs s) = (0, some v) →
    ∃ t, Fetched (program base) s (successTrace base s) t ∧
      t.mem = referenceMemory s ∧ NormalReturn s t ∧ (successTrace base s).length ≤ 29

end Quic.PTOPeriodUncapped.ARM64

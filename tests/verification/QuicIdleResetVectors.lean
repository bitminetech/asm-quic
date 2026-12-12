import Expected.QuicIdleResetArithmetic

open Quic.IdleReset

def fixedCases : List (Inputs × Timers) :=
  [ (⟨0, 0, 100, 0, 0, 0, 0, 64⟩, ⟨disabled, disabled⟩),
    (⟨0, 20, 100, 1, 0, 0, 0, 0⟩, ⟨20100, 1100⟩),
    (⟨10000, 1, 50, 0, 0, 0, 0, 1⟩, ⟨6050, disabled⟩),
    (⟨100, 0, 20, 2, 100, 300, 25, 2⟩, ⟨15920, 2020⟩),
    (⟨10, 2, 7, 0, 0, 0, 0, 64⟩, ⟨finite, disabled⟩),
    (⟨0, 0x3fffffffffffffff, 10, disabled, 0, 0, 0, 0⟩, ⟨finite, finite⟩),
    (⟨10000, 0, disabled - 1000, 1, 0, 0, 0, 0⟩, ⟨finite, finite⟩) ]

def boundaryFields : Array (Array Word) :=
  let ms := BitVec.ofNat 64 maxMilliseconds
  #[#[0, 1, 100000, disabled], #[0, 10, ms, ms+1],
    #[0, 19, disabled-1000, disabled], #[0, 1, ms, ms+1],
    #[0, 333000, 1000, disabled], #[0, 250, 251, 1 <<< (62 : Nat)],
    #[0, 25000, 17, disabled], #[0, 16, 17, 64]]

def boundaryInput (i : Nat) : Inputs :=
  let x (n : Nat) := boundaryFields[n]![(i >>> (2*n)) &&& 3]!
  ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩

/-- Independent fixture formula, matching the expected-value generator in
    idle_reset_linux.c, including its guards before the wide shift. -/
def boundaryExpected (i : Inputs) : Timers :=
  let peer := 1000 * i.peerMs.toNat
  let localUs := i.localUs.toNat
  let idle := if localUs = 0 ∨ (peer ≠ 0 ∧ peer < localUs) then peer else localUs
  let base := i.smoothUs.toNat + max 1000 (4 * i.varianceUs.toNat) + i.ackDelayUs.toNat
  let pto := if 64 ≤ i.ptoCount.toNat ∨ lastFinite < base then lastFinite
             else min lastFinite (base <<< i.ptoCount.toNat)
  let deadline (d : Nat) := BitVec.ofNat 64 (min lastFinite (i.clockUs.toNat+d))
  ⟨if idle = 0 then disabled else deadline (max idle (3 * pto)),
   if i.keepAliveMs = 0 then disabled else deadline (1000 * i.keepAliveMs.toNat)⟩

def main : IO Unit := do
  for (i, e) in fixedCases do
    unless reference i = (0, e) do
      throw (IO.userError "idle reset fixed vector differs")
  for n in [:65536] do
    let i := boundaryInput n
    unless reference i = (0, boundaryExpected i) do
      throw (IO.userError s!"idle reset boundary vector {n} differs")
  IO.println "Checked 65,543 idle-reset reference vectors"

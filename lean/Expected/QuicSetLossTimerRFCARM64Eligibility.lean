import Expected.QuicSetLossTimerRFCARM64

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod.ARM64 (addr ptr)

def probeSpaceAddress (s : State) : Word := ptr s 19 + s.mem.read64 (s.sp + 56)
def probeFlagsAddress (s : State) : Word := ptr s 19 + 72
def probeFlightAddress (s : State) : Word := probeSpaceAddress s + 488

def probeEligible (s : State) : Prop :=
  s.mem.read64 (probeFlightAddress s) ≠ 0#64 ∧
    (ptr s 20 = 2#64 → s.mem.read64 (probeFlagsAddress s) &&& 8#64 ≠ 0#64)

instance (s : State) : Decidable (probeEligible s) := by unfold probeEligible; infer_instance

def eligibilityTrace (base : Word) (s : State) : List Event :=
  [(addr base 46, [(s.sp + 56, 8)], []), (addr base 47, [], []),
   (addr base 48, [], []), (addr base 49, [(probeFlightAddress s, 8)], []),
   (addr base 50, [], [])] ++
  (if s.mem.read64 (probeFlightAddress s) = 0#64 then [] else
    [(addr base 51, [], []), (addr base 52, [], [])] ++
    (if ptr s 20 = 2#64 then
      [(addr base 53, [(probeFlagsAddress s, 8)], []), (addr base 54, [], []),
       (addr base 55, [], [])]
    else []) ++
    (if probeEligible s then [(addr base 56, [], []), (addr base 57, [], [])] else []))

def EligibilityExpected : Prop :=
  ∀ base s, HasImage base s.mem → s.status = .Running → s.pc = addr base 46 →
    s.spAligned = true → s.mem.canRead (s.sp + 56) 8 = true →
    s.mem.canRead (probeFlightAddress s) 8 = true →
    (s.mem.read64 (probeFlightAddress s) ≠ 0#64 → ptr s 20 = 2#64 →
      s.mem.canRead (probeFlagsAddress s) 8 = true) →
    ∃ t, Retired (program base) s (eligibilityTrace base s) t ∧
      t.pc = addr base (if probeEligible s then 58 else 74) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ptr t 22 = probeSpaceAddress s ∧
      (∀ reg : BitVec 5, reg ≠ 0#5 → reg ≠ 1#5 → reg ≠ 9#5 → reg ≠ 22#5 → ptr t reg = ptr s reg) ∧
      (probeEligible s → ptr t 0 = ptr s 19 ∧ ptr t 1 = ptr s 20)

end Quic.SetLossTimer.RFC9002.ARM64

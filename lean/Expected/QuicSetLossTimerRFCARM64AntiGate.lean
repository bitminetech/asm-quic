import Expected.QuicSetLossTimerRFCARM64FlightGate
import Expected.QuicSetLossTimerRFCARM64PeerGate

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (Event)

def appFlightAddress (s : State) : Word := ptr s 22 + spaceFlightOffset

def antiGateTrace (base : Word) (s : State) : List Event :=
  [(addr base 79, [(appFlightAddress s, 8)], []), (addr base 80, [], [])] ++
    if s.mem.read64 (appFlightAddress s) = 0 then peerGateTrace base s else []

def antiEligible (s : State) : Prop :=
  s.mem.read64 (appFlightAddress s) = 0 ∧ peerUnconfirmed s ∧ s.mem.read64 (ackAddress s) = unset

instance (s : State) : Decidable (antiEligible s) := by unfold antiEligible; infer_instance

def AntiGateExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 79 →
    s.mem.canRead (appFlightAddress s) 8 = true →
    (s.mem.read64 (appFlightAddress s) = 0 → s.mem.canRead (serverAddress s) 8 = true) →
    (s.mem.read64 (appFlightAddress s) = 0 → s.mem.read64 (serverAddress s) = 0#64 →
      s.mem.canRead (peerFlagsAddress s) 8 = true) →
    (s.mem.read64 (appFlightAddress s) = 0 → peerUnconfirmed s → s.mem.canRead (ackAddress s) 8 = true) →
    ∃ t, Retired (program base) s (antiGateTrace base s) t ∧
      t.pc = addr base (if antiEligible s then 89 else 107) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → ptr t reg = ptr s reg

end Quic.SetLossTimer.RFC9002.ARM64

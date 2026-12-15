import Expected.QuicSetLossTimerRFCARM64AckGate

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.SetLossTimer.ARM64 (Event)

def serverAddress (s : State) : Word := ptr s 19 + 16
def peerFlagsAddress (s : State) : Word := ptr s 19 + 72

def peerPrefix (base : Word) (s : State) : List Event :=
  [(addr base 81, [(serverAddress s, 8)], []), (addr base 82, [], [])] ++
    if s.mem.read64 (serverAddress s) ≠ 0#64 then [] else
      [(addr base 83, [(peerFlagsAddress s, 8)], []), (addr base 84, [], []), (addr base 85, [], [])]

def peerUnconfirmed (s : State) : Prop :=
  s.mem.read64 (serverAddress s) = 0#64 ∧ (s.mem.read64 (peerFlagsAddress s) &&& 8#64) = 0#64

instance (s : State) : Decidable (peerUnconfirmed s) := by unfold peerUnconfirmed; infer_instance

def PeerPrefixExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 81 →
    s.mem.canRead (serverAddress s) 8 = true →
    (s.mem.read64 (serverAddress s) = 0#64 → s.mem.canRead (peerFlagsAddress s) 8 = true) →
    ∃ t, Retired (program base) s (peerPrefix base s) t ∧
      t.pc = addr base (if peerUnconfirmed s then 86 else 107) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → ptr t reg = ptr s reg

def peerGateTrace (base : Word) (s : State) : List Event :=
  peerPrefix base s ++
    if peerUnconfirmed s then
      [(addr base 86, [(ackAddress s, 8)], []), (addr base 87, [], []), (addr base 88, [], [])]
    else []

def PeerGateExpected : Prop :=
  ∀ base (s : State), HasImage base s.mem → s.status = .Running → s.pc = addr base 81 →
    s.mem.canRead (serverAddress s) 8 = true →
    (s.mem.read64 (serverAddress s) = 0#64 → s.mem.canRead (peerFlagsAddress s) 8 = true) →
    (peerUnconfirmed s → s.mem.canRead (ackAddress s) 8 = true) →
    ∃ t, Retired (program base) s (peerGateTrace base s) t ∧
      t.pc = addr base
        (if peerUnconfirmed s ∧ s.mem.read64 (ackAddress s) = unset then 89 else 107) ∧
      t.status = .Running ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      ∀ reg : BitVec 5, reg ≠ 9#5 → ptr t reg = ptr s reg

end Quic.SetLossTimer.RFC9002.ARM64

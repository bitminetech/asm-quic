import Proofs.QuicTPReadInteger

namespace Quic.TPRead.Registered

/-- The assembly reaches ID 7 by falling through all ten tests. -/
inductive LimitTest where
  | idle | udp | maxData | localStream | remoteStream
  | streams | uniStreams | exponent | delay | cidLimit
  deriving DecidableEq

def LimitTest.key : LimitTest → Nat
  | .idle => 1
  | .udp => 3
  | .maxData => 4
  | .localStream => 5
  | .remoteStream => 6
  | .streams => 8
  | .uniStreams => 9
  | .exponent => 10
  | .delay => 11
  | .cidLimit => 14

theorem LimitTest.small (j : LimitTest) : j.key ≤ 14 := by cases j <;> decide

theorem LimitTest.compare {key : Nat} (j : LimitTest) (known : key ≤ 16) :
    BitVec.ofNat 64 key ≠ BitVec.ofNat 64 j.key ↔ key ≠ j.key := by
  have := j.small
  simp only [ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show key < 2^64 by omega),Nat.mod_eq_of_lt (show j.key < 2^64 by omega)]

end Quic.TPRead.Registered

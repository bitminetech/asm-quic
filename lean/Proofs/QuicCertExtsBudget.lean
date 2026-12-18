import Proofs.QuicCertExtsAdvance
import Expected.QuicCertExtsExecution

namespace Quic.CertExts.Registered

abbrev Continuation := Nat → ScanState → Directory → List Observation

/-- Each accepted extension pays for at most 2056 steps per OID byte
plus 4000 fixed steps. Even the shortest consumes seven bytes. The
constant allowance also pays for a final truncated or rejected item. -/
def reserve (body : Input) (pos : Nat) : Nat := 3000*(body.size-pos)+5000

theorem reserve_step {body : Input} {pos stop : Nat}
    (lo : pos + 7 ≤ stop) (hi : stop ≤ body.size) :
    reserve body stop + 2056*(stop-pos) + 4000 ≤ reserve body pos := by
  unfold reserve;omega

theorem reserve_fail {body : Input} {pos stop : Nat} (hi : stop ≤ body.size) :
    2056*(stop-pos) + 5000 ≤ reserve body pos := by
  unfold reserve;omega

end Quic.CertExts.Registered

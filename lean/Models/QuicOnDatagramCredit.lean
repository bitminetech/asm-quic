import Reference.QuicOnDatagram

namespace Quic.OnDatagram

def limbBase : Nat := 18446744073709551616

/-- Arithmetic projection of ARM64 CMP/SBCS and x86-64 CMP/SBB.
The low comparison contributes the borrow to the high comparison. -/
def borrowCredit (received sent : Nat) : Bool :=
  let available := 3 * received
  let needed := sent + maxDatagram
  let borrow := if available % limbBase < needed % limbBase then 1 else 0
  decide (available / limbBase < needed / limbBase + borrow)

/-- Arithmetic projection of the RV64 unsigned high-then-low branches. -/
def branchCredit (received sent : Nat) : Bool :=
  let available := 3 * received
  let needed := sent + maxDatagram
  decide (available / limbBase < needed / limbBase ∨
          (available / limbBase = needed / limbBase ∧ available % limbBase < needed % limbBase))

end Quic.OnDatagram

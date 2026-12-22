import Expected.QuicAppKeysRISCV64Invoke
import Expected.QuicHkdfExtractRISCV64Outcome

noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false


def RunTo (p : Placement) (base : Address) (s out : RAMMachine) (perm : Native.Rights) (trace : Trace) :=
  ∃ t u, Path base s trace.before t ∧ Run t trace.extract u ∧
    (∀ row ∈ trace.extract, ∀ a ∈ row, Native.GrantAt (scope p base s t perm) a) ∧
    Path base u trace.after out ∧ Exit p s out ∧
    trace.before.length ≤ 585 ∧ trace.extract.length ≤ 21551 ∧ trace.after.length = 15

end Quic.HkdfExtract.RISCV64

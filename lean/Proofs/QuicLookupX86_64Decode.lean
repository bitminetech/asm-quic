import Models.QuicLookupX86_64
namespace Quic.Lookup.X86_64
open Quic.Slot (TableKind)
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem widths (k : TableKind) : (encodings k).map Prod.fst = offsets ∧
    ((encodings k).map (fun row => row.2.2.len)).scanl Nat.add 0 = offsets ++ [(body k).length] ∧
    (encodings k).all (fun row => row.2.2.len == row.2.1.length) = true ∧
    body k = Linked.image .linuxX86 k ∧ offsets = Linked.offsets .linuxX86 k := by
  cases k <;> decide +kernel

end Quic.Lookup.X86_64

import Models.QuicHistoryReserveX86_64
namespace Quic.HistoryReserve.X86_64
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000

theorem widths : encodings.map Prod.fst = offsets ∧
    (encodings.map (fun row => row.2.2.len)).scanl Nat.add 0 = offsets ++ [body.length] ∧
    encodings.all (fun row => row.2.2.len == row.2.1.length) = true := by
  decide +kernel

end Quic.HistoryReserve.X86_64

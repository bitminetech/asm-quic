import Models.QuicOnStreamResetX86_64
namespace Quic.OnStreamReset.X86_64
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem widths : encodings.map Prod.fst = offsets ∧
    (encodings.map (fun row => row.2.2.len)).scanl Nat.add 0 = offsets ++ [body.length] ∧
    encodings.all (fun row => row.2.2.len == row.2.1.length) = true ∧
    body = Linked.image .linuxX86 ∧ offsets = Linked.offsets .linuxX86 := by
  decide +kernel

end Quic.OnStreamReset.X86_64

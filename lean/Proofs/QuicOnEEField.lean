import Proofs.QuicOnEESpan

namespace Quic.OnEE.Registered

inductive Field where
  | block
  | tag
  | length
  deriving DecidableEq

end Quic.OnEE.Registered

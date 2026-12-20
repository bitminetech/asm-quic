import Proofs.QuicOnClientHelloCursor

namespace Quic.OnClientHello.Registered

inductive Field where
  | legacy
  | suites
  | suite
  | block
  | tag
  | length
  | version
  | groups
  | group
  | shares
  | shareGroup
  | shareLength
  deriving DecidableEq

end Quic.OnClientHello.Registered

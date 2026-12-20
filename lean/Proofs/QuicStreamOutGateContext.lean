import Proofs.QuicStreamOutGateInput

namespace Quic.StreamOut.Registered

structure GateContext where
  c : Control
  gate : MayElicit.Input
  before : Quic.HeapAlloc.Bytes
  n : Nat

end Quic.StreamOut.Registered

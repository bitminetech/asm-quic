import Proofs.QuicAppFramesGateInput

namespace Quic.AppFrames.Registered

structure GateContext where
  c : Control
  gate : MayElicit.Input
  before : Quic.HeapAlloc.Bytes
  n : Nat

end Quic.AppFrames.Registered

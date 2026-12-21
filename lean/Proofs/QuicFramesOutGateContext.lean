import Proofs.QuicFramesOutGateInput

namespace Quic.FramesOut.Registered

structure GateContext where
  c : GateUse
  gate : MayElicit.Input
  before : Quic.HeapAlloc.Bytes
  n : Nat

end Quic.FramesOut.Registered

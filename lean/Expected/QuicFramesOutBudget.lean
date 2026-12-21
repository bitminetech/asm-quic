import Expected.QuicFramesOutAppLayout
import Expected.QuicAppFramesMachine

namespace Quic.FramesOut.Registered

def budget (b : Buffers) :=
  14300 + 32*b.slots.length + AppFrames.Registered.scanBudget b.q.arena b.slots

end Quic.FramesOut.Registered

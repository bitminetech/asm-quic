import Expected.QuicPacketBuildData
import Expected.QuicFramesOutBudget

namespace Quic.PacketBuild.Registered

def budget (b : Buffers) :=
  24000 + 32*b.slots.length + AppFrames.Registered.scanBudget b.q.arena b.slots

end Quic.PacketBuild.Registered

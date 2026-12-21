import Expected.QuicPacketBuildFrameLayout

namespace Quic.PacketBuild.Registered

/-- Public cursor passed to the frame writer on the successful header paths. -/
def payloadStart (b : Buffers) :=
  let n := if b.client then b.tokenSize else 0
  b.start + (if b.space = 2 then 1+b.destinationSize
    else if b.space = 0 then (15+b.destinationSize+(if n < 64 then 1 else 2)+n)+2
    else 15+b.destinationSize+2) + 4

end Quic.PacketBuild.Registered

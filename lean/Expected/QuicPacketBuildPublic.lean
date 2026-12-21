import Expected.QuicPacketBuildData
import Expected.QuicAppPendingBaseline

namespace Quic.PacketBuild.Registered
open Quic.AppFrames.Registered (Slot)
open Quic.Expected.AppPending.Baseline (PublicSlot)

/-- Only the stream fields observed by the pending-work scan are compared here. -/
def publicSlot (b : Buffers) (w : Word) (x : Slot) : PublicSlot :=
  let ptr := b.stream x.index
  ⟨w (ptr+24),w (ptr+32),w (ptr+48),(w (ptr+128)).setWidth 8,
    w (ptr+104),w (ptr+96),w (ptr+120)⟩

def schedule (b : Buffers) (w : Word) := b.slots.map (publicSlot b w)

end Quic.PacketBuild.Registered

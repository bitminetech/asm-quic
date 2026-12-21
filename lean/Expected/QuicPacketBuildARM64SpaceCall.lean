import Expected.QuicPacketBuildSpaceCall
import Expected.QuicPacketBuildARM64SpaceImage

namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)

def spaceChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withSpace rest (spaceRaw a.b) fun s t es =>
    ∃ i : Site os.profile, (callSite i).kind = .space ∧
      let d := spaceLoad (a.calls i)
      let machine := Space.ARM64.registered (spaceOS os)
      machine.admitted d s ∧ machine.fetched d s es t ∧
        Space.Registered.Footprint (spaceOS os).profile (machine.publicKey d s)

end Quic.PacketBuild.ARM64

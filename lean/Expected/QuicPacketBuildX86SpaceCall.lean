import Expected.QuicPacketBuildSpaceCall
import Expected.QuicPacketBuildX86SpaceImage

namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)

def spaceChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withSpace rest (spaceRaw a.b) fun s t es =>
    ∃ i : Site os.profile, (callSite i).kind = .space ∧
      let d := spaceLoad (a.calls i)
      let machine := Space.X86_64.registered (spaceOS os)
      machine.admitted d s ∧ machine.fetched d s es t ∧
        Space.Registered.Footprint (spaceOS os).profile (machine.publicKey d s)

end Quic.PacketBuild.X86_64

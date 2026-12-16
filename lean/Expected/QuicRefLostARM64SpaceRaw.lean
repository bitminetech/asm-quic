import Expected.QuicRefLostARM64SpaceRun
namespace Quic.RefLost.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered



def spaceRaw {os : OS} (l : Load os.profile) (s t : State) : Prop :=
  ∃ es, (Space.ARM64.registered (spaceOS os)).fetched (spaceLoad l) s es t

end Quic.RefLost.ARM64

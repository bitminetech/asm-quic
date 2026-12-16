import Expected.QuicRefAckedARM64FindRun
namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered



def findRaw {os : OS} (l : Load os.profile) (s t : State) : Prop :=
  ∃ es, (RefStream.ARM64.registered (findOS os)).fetched (findLoad l) s es t

end Quic.RefAcked.ARM64

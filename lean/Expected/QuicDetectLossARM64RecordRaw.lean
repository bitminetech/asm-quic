import Expected.QuicDetectLossARM64RecordRun
namespace Quic.DetectLoss.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered



def recordRaw {os : OS} (l : Load os.profile) (s t : State) : Prop :=
  ∃ es, (RecordAt.ARM64.registered (recordOS os)).fetched (recordLoad l) s es t

end Quic.DetectLoss.Machine.ARM64

import Expected.QuicStreamAdvanceARM64
import Expected.QuicStreamAdvanceModel
import Expected.QuicRangesRemoveARM64Baseline

namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

structure Services {os : OS} (a : Invocation os) (d : Load os.profile) : Prop where
  linked : removeLoad a.caller d
  code : Quic.RangesRemove.ARM64.HasImage d.actualEntry a.initial.mem

end Quic.StreamAdvance.ARM64

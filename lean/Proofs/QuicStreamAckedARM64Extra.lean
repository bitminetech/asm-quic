import Expected.QuicStreamAckedARM64Insert
import Proofs.QuicStreamLostARM64Equal
import Proofs.QuicStreamAckedARM64CallSafe
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd.Registered (Entered Runs requirements)

theorem insertEqual (os : OS) : Equal (requirements (insertModel os)) := by
  cases os with
  | linux => exact RangesAdd.ARM64.linux_equal
  | windows => exact RangesAdd.ARM64.windows_equal
  | macos => exact RangesAdd.ARM64.macos_equal

private theorem keptRun (os : RangesAdd.ARM64.OS) {load : Load os.profile}
    {es : List Obs} (h : InsertRun (RangesAdd.ARM64.registered os) load s es t) :
    StreamLoss.ARM64.Kept s t := by
  obtain ⟨u,trace,run,_,done,_⟩ := RangesAdd.ARM64.registered_execution os load s h.entered
  have eq := (RangesAdd.Registered.complete_unique
    (step := (RangesAdd.ARM64.registered os).step load s)
    (done := (RangesAdd.ARM64.registered os).complete load s)
    RangesAdd.ARM64.transition_deterministic (RangesAdd.ARM64.registered_terminal os _ _)
    (RangesAdd.ARM64.located_runs run) done h.run h.done).2
  subst u
  exact StreamLoss.ARM64.kept run

theorem insertKept {es : List Obs} (h : InsertRun (insertModel os) l s es t) :
    StreamLoss.ARM64.Kept s t := by
  cases os with
  | linux => exact keptRun .linux h
  | windows => exact keptRun .windows h
  | macos => exact keptRun .macos h

end Quic.StreamAcked.ARM64

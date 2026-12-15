import Proofs.QuicRangesAddARM64Public
import Proofs.QuicStreamLostARM64Admit
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

open Quic.CrxTouches.Registered (Chain Obs)

theorem kinds {base cont : Address} {es : List Obs}
    (run : Chain (RangesAdd.ARM64.transition base cont) s es t) :
    ∀ o ∈ es, o.fetch.kind = .fetch := by
  induction run with
  | nil => simp
  | next head _ ih =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | tail
    · obtain ⟨_,_,_,_,rfl,_⟩ := head
      rfl
    · exact ih o tail

theorem childLength : (RangesAdd.ARM64.registered os).image.length = calleeSize os.profile := by
  cases os <;> decide +kernel

end Quic.StreamLoss.ARM64

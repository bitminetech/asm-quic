import Proofs.QuicStreamLostARM64Stores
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

theorem listAt (h : At c c.d.marked 23 s) (base : reg s 20 = c.d.b.state) :
    let t := (set s 0 (c.d.b.state+128)).advancePC
    Route c s [cpu c.d.key 23 none] t ∧ At c c.d.marked 24 t := by
  refine ⟨tick (i := 23) (op := .addSubImm .W64 .ADD (.gpr 0) (.gpr 20) 128 false)
    (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩
  · change Event.caller s.pc none = _;rw [h.2];rfl
  · change (set s 0 (AddWithCarry64 (reg s 20) 128 false).1).advancePC = _
    rw [HeapAlloc.ARM64.addCarry,base]
  · change s.pc+4 = _;rw [h.2,nextAddress]

theorem fourAt (h : At c c.d.marked 25 s) :
    let t := (set s 9 4).advancePC
    Route c s [cpu c.d.key 25 none] t ∧ At c c.d.marked 26 t := by
  refine ⟨tick (i := 25) (op := .moveWide .W64 .MOVZ (.gpr 9) 4 0)
    (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial rfl,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩
  · change Event.caller s.pc none = _;rw [h.2];rfl
  · change s.pc+4 = _;rw [h.2,nextAddress]

end Quic.StreamLoss.ARM64

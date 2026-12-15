import Proofs.QuicHistoryReserveScale
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64AllocTail

namespace Quic.HistoryReserve.ARM64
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

theorem scaleRequest (h : At c c.d.a.readByte 54 s)
    (n : reg s 10 = BitVec.ofNat 64 (c.d.key.g.slots+c.d.key.g.count)) :
    let q := (set s 9 24).advancePC
    let t := (set q 0 (BitVec.ofNat 64 (requestBytes c.d.a))).advancePC
    Route c s [cpu c.d.key 54 none,cpu c.d.key 55 none] t ∧ At c c.d.a.readByte 56 t := by
  let q := (set s 9 24).advancePC
  have a : Route c s [cpu c.d.key 54 none] q := by
    refine tick (i := 54) (op := .moveWide .W64 .MOVZ (.gpr 9) 24 0)
      (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial rfl
    change Event.caller s.pc none = _
    rw [h.2];rfl
  have pc : q.pc = address c.d.b.entry 55 := by
    change s.pc+4 = _
    rw [h.2,nextAddress]
  refine ⟨a.cons (tick (i := 55) (op := .dataProc3 .W64 .MADD (.gpr 0) (.gpr 10) (.gpr 9) .xzr)
    (by decide) pc h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_),
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩
  · change Event.caller q.pc none = _
    rw [pc];rfl
  · change (set q 0 (0#64 + reg s 10 * 24)).advancePC = _
    rw [BitVec.zero_add,n,scaleBytes]
  · change q.pc+4 = _
    rw [pc,nextAddress]


end Quic.HistoryReserve.ARM64

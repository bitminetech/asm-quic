import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Restore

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

theorem success {data : Bytes} (inv : Invariant c .success data s) :
    Reaches c s .success (.returned 0) data := by
  have h : At c data 93 s := ⟨inv.1,inv.2.1⟩
  let q := (set s 0 0).advancePC
  have p : Route c s [cpu c.d.key 93 none] q := by
    refine tick (i := 93) (op := .moveWide .W64 .MOVZ (.gpr 0) 0 0)
      (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial rfl
    change Event.caller s.pc none = _
    rw [h.2];rfl
  have hq : At c data 94 q := by
    refine ⟨⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩
    change s.pc+4 = _
    rw [h.2,nextAddress]
  obtain ⟨b,hb⟩ := jumpAt (yes := 96) 8 hq (by decide) (by decide +kernel) (by unfold address;bv_omega)
  obtain ⟨t,done,last⟩ := exitBlock (status := 0) hb rfl
  exact finishBlock done (p.cons (b.cons last)) trivial

theorem failure (inv : Invariant c .failure c.d.a.readByte s) :
    Reaches c s .failure (.returned 1) c.d.a.readByte := by
  have h : At c c.d.a.readByte 95 s := ⟨inv.1,inv.2.1⟩
  let q := (set s 0 1).advancePC
  have p : Route c s [cpu c.d.key 95 none] q := by
    refine tick (i := 95) (op := .moveWide .W64 .MOVZ (.gpr 0) 1 0)
      (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial rfl
    change Event.caller s.pc none = _
    rw [h.2];rfl
  have hq : At c c.d.a.readByte 96 q := by
    refine ⟨⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩
    change s.pc+4 = _
    rw [h.2,nextAddress]
  obtain ⟨t,done,last⟩ := exitBlock (status := 1) hq rfl
  exact finishBlock done (p.cons last) trivial


end Quic.HistoryReserve.ARM64

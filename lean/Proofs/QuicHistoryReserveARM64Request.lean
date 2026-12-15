import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Prologue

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


theorem readCount (h : At c c.d.a.readByte 8 s) (req : reg s 1 = c.d.b.request) :
    let t := (set s 19 (BitVec.ofNat 64 c.d.key.g.slots)).advancePC
    Route c s [cpu c.d.key 8 (some (.read,Offset c.d.b.request 8,8))] t ∧
    At c c.d.a.readByte 9 t := by
  have eq : reg s 1 + 8 = Offset c.d.b.request 8 := by rw [req];rfl
  have effect := loadWord c.d.b.entry s 1 19 8 (h.1.permission.input _ _
    (by rw [eq];exact inputCount c.d))
  rw [eq,h.1.view.loadSlots] at effect
  refine ⟨tick (i := 8) (op := .ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 8))
    (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel)
    ?_ (.inr (.inl (inputCount c.d))) effect,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,?_⟩
  · change Event.caller s.pc (some (.read,reg s 1+8,8)) = _
    rw [h.2,eq];rfl
  · change s.pc+4 = _;rw [h.2,nextAddress]

theorem startBlock (c : Call os) :
    ∃ t, At c c.d.a.readByte (if c.d.a.requestSlots = 0 then 93 else 10) t ∧
      Registers c t .nonzero ∧ Route c c.s (events os c.d.key .start) t := by
  obtain ⟨s,h,state,req,p⟩ := prologue c
  obtain ⟨p1,h1⟩ := moveAt 27 0 h (by decide) (by decide +kernel) state rfl
  obtain ⟨p2,h2⟩ := readCount h1 req
  obtain ⟨p3,h3⟩ := zeroAt (yes := 93) 19 336 (c.d.a.requestSlots = 0) h2
    (by decide) (by decide +kernel) (by unfold address;bv_omega) (slotsEmpty c.d (slotLimit c.data))
  exact ⟨_,h3,⟨rfl,rfl,req⟩,.append p (p1.cons (p2.cons p3))⟩

end Quic.HistoryReserve.ARM64

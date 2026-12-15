import Proofs.QuicStreamLostARM64Stack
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

theorem pairAt (h : At c c.d.marked 24 s)
    (left : reg s 21 = c.d.start) (right : reg s 22 = c.d.q.stop) :
    let t := (spill c (spill c s 96 c.d.start) 104 c.d.q.stop).advancePC
    Route c s [cpu c.d.key 24 (some (.write,Offset (fp c.d.b) 96,16))] t ∧
      At c c.d.marked 25 t := by
  have ready := (h.1.spilled (packet0 os) c.d.start).spilled (packet8 os) c.d.q.stop
  have addr : s.sp + 96 = slot c.d.b os.profile 96 := by rw [spIs h.1];rfl
  have addr' : s.sp + 96 + 8 = slot c.d.b os.profile 104 := by rw [addr];exact offPlus _ 96 8
  refine ⟨tick (i := 24) (op := .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 96))
    (by decide) h.2 h.1.live h.1.permission.caller (by decide +kernel) ?_
    (.inr (onStack c (by decide) (by decide))) ?_,
    ⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,?_⟩
  · change Event.caller s.pc (some (.write,s.sp+96,16)) = _
    rw [h.2,h.1.sp];rfl
  · change (if !s.spAligned then _ else _) = _
    rw [spOK h.1]
    change (if !(s.mem.canWrite (s.sp+96) 8 && s.mem.canWrite (s.sp+96+8) 8) then _ else _) = _
    rw [addr',addr,h.1.permission.stackWrite _ _ (spillSafe c (packet0 os)),
      h.1.permission.stackWrite _ _ (spillSafe c (packet8 os))]
    change (s.setMem ((s.mem.write64 (s.sp+96) (reg s 21)).write64 (s.sp+96+8) (reg s 22))).advancePC = _
    rw [addr',addr,left,right];rfl
  · change s.pc+4 = _;rw [h.2,nextAddress]

end Quic.StreamLoss.ARM64

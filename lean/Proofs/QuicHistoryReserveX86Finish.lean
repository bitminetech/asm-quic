import Proofs.QuicCrxTouchesX86Blocks
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Setup

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}


open Quic.CrxTouches.X86_64 (testCount test testZero jumpTaken)

theorem finishCopy {data : Bytes} {dest cap : Nat}
    (h : Invariant c (.copying dest cap (retained c.d.a).length) data s) :
    Reaches c s .finish (.publishing dest cap) data := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_,_,left⟩ := regs
  have countEq : c.d.key.g.count = (retained c.d.a).length := (scanCount c.d.l).1
  simp only [countEq,Nat.sub_self] at left
  let q := testCount s
  let t := {q with rip := Offset c.d.b.entry 390}
  have pc2 : q.rip = Offset c.d.b.entry 353 := by
    change s.rip + 3 = _
    rw [pc];change Offset c.d.b.entry 350 + 3 = _
    unfold Offset;bv_omega
  have first : Route c s [cpu c.d.key 350 3 none none] q := by
    refine tick (i := 88) (by decide) pc ready.live ready.code.caller rfl ?_ ?_ (test s ready.live)
    · change (s.rip,3,none,none) = (_ : Access)
      rw [pc];rfl
    · simp [Safe]
  have last : Route c q [cpu c.d.key 353 2 none none] t := by
    refine tick (i := 89) (by decide) pc2 ready.live ready.code.caller rfl ?_ ?_
      (jumpTaken q ready.live .e 35 _ ?_ ?_ (canonicalAt c 390 (by decide)))
    · change (q.rip,2,none,none) = (_ : Access)
      rw [pc2];rfl
    · simp [Safe]
    · rw [show q = testCount s from rfl,testZero,left];rfl
    · rw [pc2];unfold Offset;bv_omega
  have route : Route c s (events os c.d.key .finish) t := first.cons last
  refine finishBlock ?_ route trivial
  exact ⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,
    rfl,r₁,r₂,r₃,r₄,r₅,r₆⟩


end Quic.HistoryReserve.X86_64

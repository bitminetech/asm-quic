import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Transfer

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

open Quic.CrxTouches.X86_64 (testCount test testZero jumpSkipped)

theorem enterCopy {data next : Bytes} {dest cap i : Nat} (it : Iteration c.d dest i data next)
    (h : Invariant c (.copying dest cap i) data s) :
    ∃ t, At c next 377 t ∧ Registers c t (.copying dest cap i) ∧
      Route c s (cpu c.d.key 350 3 none none :: cpu c.d.key 353 2 none none ::
        recordEvents (os := os) c.d dest i) t := by
  obtain ⟨ready,pc,regs⟩ := h
  have left : s.regs.rcx ≠ 0 := by
    rw [show s.regs.rcx = BitVec.ofNat 64 (c.d.key.g.count - i) from regs.2.2.2.2.2.2.2.2]
    exact it.positive
  let q := testCount s
  let t := {q with rip := Offset c.d.b.entry 355}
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
      (jumpSkipped q ready.live .e 35 _ ?_ ?_)
    · change (q.rip,2,none,none) = (_ : Access)
      rw [pc2];rfl
    · simp [Safe]
    · rw [show q = testCount s from rfl,testZero];simp;exact left
    · rw [pc2];unfold Offset;bv_omega
  have front : At c data 355 t :=
    ⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  obtain ⟨u,hu,ru,path⟩ := copyData (cap := cap) it front regs
  exact ⟨u,hu,ru,first.cons (last.cons path)⟩


end Quic.HistoryReserve.X86_64

import Proofs.QuicStreamLostARM64Mark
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

theorem retryBlock (h : At c c.d.m 13 s) (g : Inputs c s)
    (fin : reg s 3 = c.d.q.fin) (flags : reg s 9 = c.d.s.flags) (live : c.d.key.reset = false) :
    ∃ t, At c c.d.marked 18 t ∧ Inputs c t ∧ Route c s (retryEvents c.d.key) t := by
  obtain ⟨p,h'⟩ := zeroAt (yes := 18) 3 20 (c.d.q.fin = 0) h (by decide)
    (by decide +kernel) (by unfold address;bv_omega) (by rw [fin])
  by_cases z : c.d.q.fin = 0
  · have eq : c.d.marked = c.d.m := by simp [Data.marked,StreamLost.mark,StreamLost.retryFin,z]
    rw [if_pos z] at h' p
    rw [← eq] at h'
    refine ⟨_,h',(by exact ⟨g.state,g.first,g.stop,g.zero⟩),?_⟩
    unfold retryEvents
    rw [if_pos (show c.d.key.q.fin = 0 from z)]
    exact p
  rw [if_neg z] at h' p
  obtain ⟨q,hq⟩ := loadAt 10 20 200 h' (by decide) (by decide +kernel)
    (by change reg s 20 + 200 = _;rw [g.state];rfl) h'.1.view.acks rfl
  obtain ⟨r,hr⟩ := bitBranch (yes := 18) .W64 10 63 12 hq (by decide)
    (by decide +kernel) (by unfold address;bv_omega) c.d.key.finAcked rfl
  unfold retryEvents
  rw [if_neg (show c.d.key.q.fin ≠ 0 from z)]
  cases ack : c.d.key.finAcked with
  | true =>
    have eq : c.d.marked = c.d.m := by
      have yes : c.d.s.acks.getLsbD 63 = true := ack
      simp only [Data.marked,StreamLost.mark,StreamLost.retryFin,yes,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false]
    rw [ack] at hr r
    rw [← eq] at hr
    exact ⟨_,hr,(by exact ⟨g.state,g.first,g.stop,g.zero⟩),p.cons (q.cons r)⟩
  | false =>
    rw [ack] at hr r
    have retry : c.d.key.retry = true := by
      have nz : c.d.key.q.fin ≠ 0 := z
      unfold Public.retry
      rw [live,ack,show (c.d.key.q.fin != 0) = true from bne_iff_ne.mpr nz]
      rfl
    obtain ⟨_,a,b,path⟩ := markBlock hr ⟨g.state,g.first,g.stop,g.zero⟩ flags retry
    exact ⟨_,a,b,p.cons (q.cons (r.cons path))⟩

end Quic.StreamLoss.ARM64

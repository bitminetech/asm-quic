import Proofs.QuicStreamLostARM64Clip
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

def InsertBlock (os : OS) := ∀ (c : Call os) s, At c c.d.marked 23 s →
    Clipped c s → c.d.key.needed = true →
    ∃ t es, Reached c t es ∧ Route c s (invokeEvents c.d.key ++ es.map Event.add) t

theorem compose (insert : InsertBlock os) : Body os := by
  intro c s h slot req
  obtain ⟨a,ha,g,fin,flags,ra⟩ := resetBlock h slot req
  unfold middle
  cases live : c.d.key.reset with
  | true =>
    have skip : c.d.key.needed = false := by simp [Public.needed,live]
    simp only [live,if_true] at ha
    rw [← c.d.reset live] at ha
    exact ⟨a,[],⟨ha,g.zero,c.d.noInsert skip _,by decide⟩,by simpa using ra⟩
  | false =>
    simp only [live,Bool.false_eq_true,if_false] at ha
    obtain ⟨b,hb,k,rb⟩ := retryBlock ha g fin flags live
    obtain ⟨v,hv,w,rv⟩ := clipBlock hb k live
    cases need : c.d.key.needed with
    | false =>
      simp only [need,if_true] at hv
      rw [← c.d.skip need] at hv
      refine ⟨v,[],⟨hv,w.zero,c.d.noInsert need _,by decide⟩,?_⟩
      simpa only [Bool.false_eq_true,if_false,List.append_nil] using ra.append (rb.append rv)
    | true =>
      simp only [need,Bool.true_eq_false,if_false] at hv
      obtain ⟨t,es,r,rt⟩ := insert c v hv w need
      refine ⟨t,es,r,?_⟩
      simpa only [Bool.false_eq_true,if_false,if_true,List.append_assoc] using
        ra.append (rb.append (rv.append rt))

end Quic.StreamLoss.ARM64

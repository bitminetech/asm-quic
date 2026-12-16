import Proofs.QuicStreamLostRISCV64Clip
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

def InsertBlock := ∀ (c : Call) s, At c c.g.d.marked 86 s →
    Clipped c s → c.g.d.key.needed = true →
    ∃ t es, Reached c t es ∧ Tracked c s (invokeEvents c.g.d.key ++ es.map Event.add) t

theorem compose (insert : InsertBlock) : Body := by
  intro c s h slot req
  obtain ⟨a,ha,g,fin,flags,ra⟩ := resetBlock h slot req
  unfold middle
  cases live : c.g.d.key.reset with
  | true =>
    have skip : c.g.d.key.needed = false := by simp [Public.needed,live]
    simp only [live,if_true] at ha
    rw [← c.g.d.reset live] at ha
    exact ⟨a,[],⟨ha,g.zero,c.g.d.noInsert skip _,by decide⟩,by simpa using ra⟩
  | false =>
    simp only [live,Bool.false_eq_true,if_false] at ha
    obtain ⟨b,hb,k,rb⟩ := retryBlock ha g fin flags live
    obtain ⟨v,hv,w,rv⟩ := clipBlock hb k live
    cases need : c.g.d.key.needed with
    | false =>
      simp only [need,if_true] at hv
      rw [← c.g.d.skip need] at hv
      refine ⟨v,[],⟨hv,w.zero,c.g.d.noInsert need _,by decide⟩,?_⟩
      simpa only [Bool.false_eq_true,if_false,List.append_nil] using ra.append (rb.append rv)
    | true =>
      simp only [need,Bool.true_eq_false,if_false] at hv
      obtain ⟨t,es,r,rt⟩ := insert c v hv w need
      refine ⟨t,es,r,?_⟩
      simpa only [Bool.false_eq_true,if_false,if_true,List.append_assoc] using
        ra.append (rb.append (rv.append rt))

end Quic.StreamLoss.RVBody

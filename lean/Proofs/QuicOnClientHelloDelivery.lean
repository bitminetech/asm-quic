import Expected.QuicOnClientHelloResult
import Proofs.QuicOnClientHelloReaderSlice
import Proofs.QuicOnClientHelloSessionWrite
import Proofs.QuicOnClientHelloMatchCharge

namespace Quic.OnClientHello
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire Context)

namespace Registered
open Quic.TPRead.Registered (context state prefix_state outcome_reference)

variable {p : Profile} {b : Buffers} {m s t : Bytes} {n : Nat}
  {lo : Address} {xs tail : Wire} {r : ReaderPlan p}

theorem charge_eq : steps = matchCharge readerCost := by
  funext x
  rcases x with es|⟨es|⟨es|⟨es|es⟩⟩⟩ <;> rfl

theorem Span.bounded (h : Span b s lo (xs ++ tail)) (m : Bytes) :
    xs.length ≤ (incomingWire b m).length := by
  rw [incoming_size]
  have := h.slice
  unfold Quic.HeapFree.Registered.inside at this
  omega

theorem Geometry.outsideSession (g : Geometry p b) {v : Address} (hit : b.session.Contains v) :
    ¬ b.record.Contains v ∧ ¬ (b.scratch p).Contains v ∧ ¬ b.staging.Contains v :=
  ⟨fun w => g.recordApart (r := b.session) (by simp) v w hit,
   fun w => g.sessionStack v (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b) w) hit,
   fun w => g.stageApart v w hit⟩

theorem Delivery.rejected (g : Geometry p b) (same : Unpublished p b m t)
    (choice : prepare (sentRetry b m) (incomingWire b m) = .error n) : Delivery p b m t n := by
  refine ⟨⟨⟨none,?_,?_⟩,?_⟩,fun v hv => same v hv.2.1 hv.2.2.1,fun _ => same⟩
  · rw [reference,choice,prefix_state (same.record g)]
  · intro v hit
    exact same v (g.outsideSession hit).2.1 (g.outsideSession hit).2.2
  · rw [after,choice]
    exact same.record g

theorem selectedRecord (g : Geometry p b) (t : Bytes) (sel : Selection) :
    SameRecord (view (selectedBytes b t sel) b.connection) (view t b.connection) := by
  intro i hi
  let v := b.connection + BitVec.ofNat 64 i
  have pos : v.toNat = b.connection.toNat + i :=
    Quic.HeapAlloc.Registered.offset_nat g.record (show i + 1 ≤ TPRead.Registered.extent by omega) (by decide)
  have hit : b.record.Contains v := by simp only [Region.Contains,Buffers.record,pos];omega
  unfold view
  rw [← pos]
  exact selectedKept g sel t v (g.recordApart (r := b.session) (by simp) _ hit)

theorem selectedSame {i : Nat} (eq : t i = m i) (sel : Selection) (b : Buffers) :
    selectedBytes b t sel i = selectedBytes b m sel i := by
  simp only [selectedBytes,Quic.HeapAlloc.Write.apply,eq]

theorem Delivery.reader {sel : Selection} (g : Geometry p b) (same : Unpublished p b m s)
    (choice : prepare (sentRetry b m) (incomingWire b m) = .ok (sel,xs))
    (result : TPRead.Registered.outcome (view s b.connection) (view t b.connection) xs n)
    (kept : ∀ v : Address, TPRead.Registered.untouched p (r.buffers b lo (endOf lo xs)) v →
      t v.toNat = s v.toNat)
    (rollback : n ≠ 0 → ∀ v : Address,
      ¬ ((r.buffers b lo (endOf lo xs)).scratch p).Contains v → t v.toNat = s v.toNat) :
    Delivery p b m (if BitVec.ofNat 64 n = 0 then selectedBytes b t sel else t) n := by
  have record := same.record g
  have final := outcome_reference result
  rw [record.ctx,prefix_state record] at final
  have restored (v : Address) (hr : ¬ b.record.Contains v) (hs : ¬ (b.scratch p).Contains v)
      (ha : ¬ b.staging.Contains v) : t v.toNat = m v.toNat :=
    (kept _ ⟨hr,fun hit => hs (Quic.StreamFree.Registered.submem (g.readerScratch r lo _) hit)⟩).trans
      (same v hs ha)
  have exactRecord : SameRecord (view t b.connection)
      (after (view m b.connection) (sentRetry b m) (incomingWire b m)) := by
    rw [after,choice]
    exact fun i hi => (result.2 i hi).trans (record.applyReader xs i hi)
  have codes : n = 0 ∨ n = 8 := by
    rw [result.1,TPRead.reference]
    split <;> simp
  rcases codes with zero|err
  · subst n
    rw [if_pos (by rfl)]
    have words := selectedRecord g t sel
    refine ⟨⟨⟨some sel,?_,?_⟩,fun i hi => (words i hi).trans (exactRecord i hi)⟩,?_,by simp⟩
    · simp only [reference,choice]
      rw [← final,prefix_state words]
      rfl
    · intro v hit
      obtain ⟨hr,hs,ha⟩ := g.outsideSession hit
      exact selectedSame (restored v hr hs ha) sel b
    · intro v hv
      exact (selectedKept g sel t v hv.2.2.2).trans (restored v hv.1 hv.2.1 hv.2.2.1)
  · subst n
    rw [if_neg (by decide)]
    have undo : Unpublished p b m t := by
      intro v hs ha
      exact (rollback (by decide) v (fun hit =>
        hs (Quic.StreamFree.Registered.submem (g.readerScratch r lo _) hit))).trans (same v hs ha)
    refine ⟨⟨⟨none,?_,?_⟩,exactRecord⟩,fun v hv => undo v hv.2.1 hv.2.2.1,fun _ => undo⟩
    · simp only [reference,choice]
      rw [← final,prefix_state (undo.record g)]
      rfl
    · intro v hit
      exact undo v (g.outsideSession hit).2.1 (g.outsideSession hit).2.2

theorem readerCharge (log : ReaderLog) :
    cost steps [.nested .params (.inr (.inr (.inr (.inr log))))] = readerCost log := by
  simp [cost,steps]

end Registered
end Quic.OnClientHello

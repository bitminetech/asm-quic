import Expected.QuicOnEEResult
import Proofs.QuicOnEEReaderSlice
import Proofs.QuicOnEESelection

namespace Quic.OnEE
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire Context)

theorem PublicBlock.refl (c : Context) (xs : Wire) : PublicBlock c c xs xs := by
  cases read : extension xs with
  | none => exact .stop rfl rfl read read
  | some triple =>
    obtain ⟨tag,v,rest⟩ := triple
    exact .next read read rfl (fun _ => rfl) (fun _ => .refl _ _) (PublicBlock.refl c rest)
termination_by xs.length
decreasing_by rw [extension_size read];omega

theorem PublicMessage.refl (c : Context) (xs : Wire) : PublicMessage c c xs xs := by
  cases read : word xs with
  | none => exact .short rfl read read
  | some pair =>
    obtain ⟨n,body⟩ := pair
    exact .body read read rfl (fun _ => .refl _ _)

namespace Registered
open Quic.TPRead.Registered (context state prefix_state outcome_reference)

variable {p : Profile} {b : Buffers} {m s t : Bytes} {n : Nat}
  {lo : Address} {xs tail : Wire} {r : ReaderPlan p}

theorem charge_eq : steps = charge readerCost := by
  funext x
  rcases x with es|⟨es|es⟩ <;> rfl

theorem Span.bounded (h : Span b s lo (xs ++ tail)) (m : Bytes) :
    xs.length ≤ (incomingWire b m).length := by
  rw [incoming_size]
  have := h.slice
  unfold Quic.HeapFree.Registered.inside at this
  omega

theorem Delivery.rejected (g : Geometry p b) (same : Unpublished p b m t)
    (choice : parameters (incomingWire b m) = .error n) : Delivery p b m t n := by
  refine ⟨⟨?_,?_⟩,fun v hv => same v hv.2.1 hv.2.2,fun _ => same⟩
  · rw [reference,choice,prefix_state (same.record g)]
  · rw [after,choice]
    exact same.record g

theorem Delivery.reader (g : Geometry p b) (same : Unpublished p b m s)
    (choice : parameters (incomingWire b m) = .ok xs)
    (result : TPRead.Registered.outcome (view s b.connection) (view t b.connection) xs n)
    (kept : ∀ v : Address, TPRead.Registered.untouched p (r.buffers b lo (endOf lo xs)) v →
      t v.toNat = s v.toNat)
    (rollback : n ≠ 0 → ∀ v : Address,
      ¬ ((r.buffers b lo (endOf lo xs)).scratch p).Contains v → t v.toNat = s v.toNat) :
    Delivery p b m t n := by
  have record := same.record g
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [reference,choice,outcome_reference result,record.ctx,prefix_state record]
  · rw [after,choice]
    exact fun i hi => (result.2 i hi).trans (record.applyReader xs i hi)
  · exact fun v hv => (kept v (g.readerKept r lo _ hv)).trans (same v hv.2.1 hv.2.2)
  · intro err v hv ha
    exact (rollback err v (fun hit =>
      hv (Quic.StreamFree.Registered.submem (g.readerScratch r lo _) hit))).trans (same v hv ha)

theorem readerCharge (log : ReaderLog) :
    cost steps [.nested .params (.inr (.inr log))] = readerCost log := by
  simp [cost,steps]

end Registered
end Quic.OnEE

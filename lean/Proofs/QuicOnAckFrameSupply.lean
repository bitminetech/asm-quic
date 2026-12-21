import Proofs.QuicOnAckGoneEntry

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.Put24.Contract (Profile)

/-- The frame list is interpreted after the accounting stores and each
    preceding frame action. Its permissions only depend on portable data
    inside the arena. The child can use any disjoint request placement. -/
structure FrameSupply (b : Buffers) (off : Nat) (before : Bytes) where
  frame : ∀ {m arg j freed u f}, RecordGone.Same b.extent m (arenaBytes b before) →
    RecordGone.request arg = ⟨b.conn,off,true⟩ →
    RecordGone.Progress b.extent m arg j freed u →
    (RecordGone.frameCalls m ⟨b.conn,off,true⟩)[j]? = some f →
    ∀ c : RecordGone.Registered.Buffers, c.state = b.arena → c.extent = b.extent →
      RecordGone.Registered.FrameData c u f
  resident : ∀ {m arg j freed u f} (eq : RecordGone.Same b.extent m (arenaBytes b before))
    (req : RecordGone.request arg = ⟨b.conn,off,true⟩)
    (prev : RecordGone.Progress b.extent m arg j freed u)
    (idx : (RecordGone.frameCalls m ⟨b.conn,off,true⟩)[j]? = some f)
    (c : RecordGone.Registered.Buffers) (st : c.state = b.arena) (sz : c.extent = b.extent),
    (frame eq req prev idx c st sz).layout.heapOffset ≤ off

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
  {r : Ring} {i n : Nat} {row : Receipt}

theorem Retirement.input (h : Retirement b m r n i row) (g : Geometry p b)
    (bank : Installed p b m t (goneSlots p b (BitVec.ofNat 64 (r.slot i)) slots))
    (supply : FrameSupply b (r.slot i) m) :
    ∃ input : RecordGone.Registered.Input t (goneBuffers p b), RecordGone.Registered.Resident input := by
  have same : RecordGone.Same b.extent (arenaBytes b t) (arenaBytes b m) := bank.relative g
  have req := (bank.request g).1
  rw [h.ring.position g h.index] at req
  let data : RecordGone.Registered.Input t (goneBuffers p b) :=
    ⟨h.entry g bank,fun prev idx => supply.frame same req prev
      (by rw [req] at idx;exact idx) _ rfl rfl⟩
  refine ⟨data,?_⟩
  intro j freed u f prev idx
  rw [req] at idx ⊢
  exact supply.resident same req prev idx _ rfl rfl

end Quic.OnAck.Registered

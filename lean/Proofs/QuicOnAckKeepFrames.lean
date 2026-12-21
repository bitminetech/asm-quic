import Proofs.QuicOnAckFrameKeep

namespace Quic.OnAck.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.Put24.Contract (Profile)
open Quic.RecordGone (Same)

set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

structure FrameRights (b : Buffers) (r : Ring) (i : Nat) (before : Bytes)
    extends FrameSupply b (r.slot i) before where
  loan : ∀ {m arg j freed u f} (eq : Same b.extent m (arenaBytes b before))
    (req : RecordGone.request arg = ⟨b.conn,r.slot i,true⟩)
    (prev : RecordGone.Progress b.extent m arg j freed u)
    (idx : (RecordGone.frameCalls m ⟨b.conn,r.slot i,true⟩)[j]? = some f)
    (c : RecordGone.Registered.Buffers) (st : c.state = b.arena) (sz : c.extent = b.extent),
    References (frame eq req prev idx c st sz) r

variable {p : Profile} {b : Buffers} {r : Ring} {i n : Nat} {row : Receipt}
  {m initial arg u : Bytes} {k : Nat} {freed : List Nat}

theorem Retirement.infoAt (h : Retirement b m r n i row) (g : Geometry p b)
    (eq : Same b.extent initial (arenaBytes b m)) :
    RecordGone.info initial ⟨b.conn,r.slot i,true⟩ = row.markedInfo.toNat := by
  have fit : r.slot i+16+8 ≤ b.extent := by have := (h.ring.inside h.index).2;omega
  refine Eq.trans (b := RecordGone.readLE (arenaBytes b m) (r.slot i+16) 8) ?_ ?_
  · exact StreamDropRx.readLE_agree fun j hj => eq _ (by dsimp;omega)
  rw [arenaWord g _ fit,BitVec.ofNat_add,← BitVec.add_assoc]
  exact congrArg BitVec.toNat h.info

theorem FrameRights.keep (supply : FrameRights b r i m) (h : Retirement b m r n i row)
    (g : Geometry p b) (eq : Same b.extent initial (arenaBytes b m))
    (req : RecordGone.request arg = ⟨b.conn,r.slot i,true⟩)
    (prev : RecordGone.Progress b.extent initial arg k freed u)
    (j : Nat) (bound : j < b.extent) (hit : RecoveryByte b r j) :
    u j = RecordGone.account initial ⟨b.conn,r.slot i,true⟩ j := by
  induction prev with
  | start same => rw [same j bound,req]
  | @advance k old before f released out prev index step ih =>
    rw [req] at index
    let c : RecordGone.Registered.Buffers := ⟨0,b.arena,0,0,0,b.extent⟩
    have facts := RecordGone.Registered.get_frame _ _ index
    have lt := (List.getElem?_eq_some_iff.mp index).1
    rw [RecordGone.call_count,h.infoAt g eq] at lt
    have fit : f.reference < 2^64 := by
      have := h.live.marked.2.2
      have := (h.ring.inside h.index).2
      have := g.extent
      rw [facts.2.2.1]
      dsimp only
      omega
    have rights := supply.loan eq req prev index c rfl rfl
    exact (applyKeep _ rights facts.1 fit facts.2.2.2 step bound hit).trans ih

theorem Retired.accounting (result : Retired b (r.slot i) m u)
    (supply : FrameRights b r i m) (h : Retirement b m r n i row) (g : Geometry p b) :
    ∃ initial, Same b.extent initial (arenaBytes b m) ∧
      ∀ j < b.extent, RecoveryByte b r j →
        arenaBytes b u j = RecordGone.account initial ⟨b.conn,r.slot i,true⟩ j := by
  obtain ⟨initial,arg,eq,req,_,prev,_⟩ := result
  exact ⟨initial,eq,supply.keep h g eq req prev⟩

end Quic.OnAck.Registered

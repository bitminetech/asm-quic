import Proofs.QuicRefLostRouting
import Proofs.QuicStreamDropRxWords

namespace Quic.RefLost.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.RangesAdd (readWord)
open Quic.RefAcked (lookup)

def perform (m : Bytes) (r : Request) : Route → Action
  | .ignore => .ignore
  | .retire => .word (r.conn.toNat+224) (BitVec.ofNat 64 (readLE m (r.ref.toNat+4) 4))
  | .advertise mask => setFlag m (r.conn.toNat+72) mask
  | .lookup mask =>
    let slot := lookup m r.ref.toNat
    if slot = 0 then .ignore
    else if mask = 0 then .stream slot.toNat (lossRequest m r.ref.toNat)
    else setFlag m (slot.toNat+48) mask
  | .crypto =>
    let p := r.spaceBase
    if (readWord m p).getLsbD 2 then .ignore
    else
      let sent := readWord m (p+384)
      let start := first m r.ref.toNat
      .word (p+384) (if start < sent then start else sent)

theorem action_route (m : Bytes) (r : Request) :
    action m r = perform m r (route (m r.ref.toNat)) := by
  rw [route_by_tag]
  unfold action
  dsimp only
  generalize (m r.ref.toNat).toNat = tag
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rcases tag with _ | tag
  · rfl
  rfl

theorem loss_ordered (m : Bytes) (off : Nat) :
    (lossRequest m off).first ≤ (lossRequest m off).stop := by
  have x := StreamDropRx.readLE_bound m (off+8) 6
  have y := StreamDropRx.readLE_bound m (off+14) 2
  change readLE m (off+8) 6 < 2^48 at x
  change readLE m (off+14) 2 < 2^16 at y
  simp only [lossRequest,first,BitVec.le_def,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem loss_fin (m : Bytes) (off : Nat) :
    (lossRequest m off).fin = 0 ∨ (lossRequest m off).fin = 1 := by
  have h : (m (off+1)).toNat % 2 = 0 ∨ (m (off+1)).toNat % 2 = 1 := by omega
  rcases h with h | h <;> simp [lossRequest,h]

end Quic.RefLost.Registered

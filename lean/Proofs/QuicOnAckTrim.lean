import Proofs.QuicOnAckGrowthRound
import Reference.QuicRingTidy

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt written)
open Quic.RingTidy (nextHead nextCount removed slot)

def recordBase (b : Buffers) (r : Ring) := b.arena + BitVec.ofNat 64 r.base
def infoWord (b : Buffers) (r : Ring) (i : Nat) :=
  recordBase b r + (BitVec.ofNat 64 i <<< (7 : Nat)) + 16
def recordLive (b : Buffers) (r : Ring) (m : Bytes) (i : Nat) :=
  (wordAt m (infoWord b r i)).getLsbD 24
def trimmed (b : Buffers) (r : Ring) (n : Nat) (m : Bytes) :=
  (nextHead (recordLive b r m) r.capacity r.head n,nextCount (recordLive b r m) r.capacity r.head n)
def trimmedState (b : Buffers) (r : Ring) (n : Nat) (m : Bytes) :=
  let result := trimmed b r n m
  written (written m (b.connection + 2208) (BitVec.ofNat 64 result.1))
    (b.connection + 2216) (BitVec.ofNat 64 result.2)

variable {b : Buffers} {p : Profile} {m mem : Bytes} {r : Ring} {n i : Nat}

theorem RingView.records (h : RingView b m r n) :
    b.arena + sent b m = recordBase b r := by
  rw [recordBase,← h.base,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem infoAddress (b : Buffers) (r : Ring) (i : Nat) :
    infoWord b r i = b.arena + BitVec.ofNat 64 (r.base + 128*i + 16) := by
  have shift : (BitVec.ofNat 64 i <<< (7 : Nat)) = BitVec.ofNat 64 (128*i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    omega
  unfold infoWord recordBase
  rw [shift,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
  simp only [BitVec.add_assoc]
  rfl

theorem RingView.address (h : RingView b m r n) (g : Geometry p b) (hi : i < r.capacity) :
    Quic.HeapFree.Registered.inside b.state (infoWord b r i) 8 ∧ (infoWord b r i).toNat % 8 = 0 := by
  have fit : r.base + 128*i + 16 + 8 ≤ b.state.size := by
    change _ ≤ b.extent
    have := h.fits
    omega
  rw [infoAddress]
  refine ⟨inside_offset g.state fit (by decide),?_⟩
  have pos : (b.arena + BitVec.ofNat 64 (r.base + 128*i + 16)).toNat =
    b.arena.toNat + (r.base + 128*i + 16) := offset_nat g.state fit (by decide)
  rw [pos]
  have := g.aligned b.arena (by simp)
  have := h.aligned
  omega

theorem trimmed_eq (b : Buffers) (r : Ring) (n : Nat) (m : Bytes)
    {active : Nat → Bool} (lt : r.head < r.capacity)
    (live : ∀ i < r.capacity, active i = recordLive b r m i) :
    (nextHead active r.capacity r.head n,nextCount active r.capacity r.head n) =
    trimmed b r n m := by
  have same : (fun j => active (slot r.capacity r.head j)) =
      (fun j => recordLive b r m (slot r.capacity r.head j)) :=
    funext fun _ => live _ (Nat.mod_lt _ (by omega))
  unfold trimmed nextHead nextCount removed
  rw [same]

end Quic.OnAck.Registered

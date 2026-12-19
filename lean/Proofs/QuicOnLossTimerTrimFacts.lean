import Expected.QuicOnLossTimerTrim
import Proofs.QuicOnLossTimerDetectorArgs
import Proofs.QuicOnLossTimerTimerInputs

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.DetectLoss.Registered (Ring)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt written)
open Quic.RangesAdd (readWord)
open Quic.RingTidy (nextHead nextCount removed slot)

variable {b : Buffers} {p : Profile} {m mem : Bytes} {r : Ring} {n i : Nat}

theorem Geometry.ringOffset (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 2520) :
    wordAt m (b.connection + BitVec.ofNat 64 d) = readWord (nodeData b m) (b.conn+d) := by
  rw [StreamAdvance.wordLE]
  change _ = BitVec.ofNat 64 (HeapAlloc.readLE (view m b.state) (b.conn+d) 8)
  rw [read_view,wordAt,Buffers.connection,BitVec.add_assoc,← BitVec.ofNat_add]
  have addr : (b.state + BitVec.ofNat 64 (b.conn+d)).toNat = b.state.toNat + (b.conn+d) :=
    offset_nat g.state (w := 8) (by change _ ≤ b.extent; have := g.slot;omega) (by decide)
  rw [addr]

theorem RingShape.words (h : RingShape b r n (nodeData b m)) (g : Geometry p b) :
    wordAt m (b.connection + 2192) = BitVec.ofNat 64 r.base ∧
    (wordAt m (b.connection + 2200)).toNat = r.capacity ∧
    (wordAt m (b.connection + 2208)).toNat = r.head ∧
    (wordAt m (b.connection + 2216)).toNat = n := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (g.ringOffset (d := 2192) (by decide)).trans
      (by rw [← h.base,BitVec.ofNat_toNat,BitVec.setWidth_eq])
  · exact (congrArg BitVec.toNat (g.ringOffset (d := 2200) (by decide))).trans h.capacity
  · exact (congrArg BitVec.toNat (g.ringOffset (d := 2208) (by decide))).trans h.head
  · exact (congrArg BitVec.toNat (g.ringOffset (d := 2216) (by decide))).trans h.countWord

theorem infoAddress (b : Buffers) (r : Ring) (i : Nat) :
    infoWord b r i = b.state + BitVec.ofNat 64 (r.base + 128*i + 16) := by
  have shift : (BitVec.ofNat 64 i <<< (7 : Nat)) = BitVec.ofNat 64 (128*i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    omega
  unfold infoWord recordBase
  rw [shift,BitVec.ofNat_add,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]
  simp only [BitVec.add_assoc]
  rfl

theorem RingShape.address (h : RingShape b r n m) (g : Geometry p b) (hi : i < r.capacity) :
    inside b.arena (infoWord b r i) 8 ∧ (infoWord b r i).toNat % 8 = 0 := by
  have fit : r.base + 128*i + 16 + 8 ≤ b.arena.size := by
    change _ ≤ b.extent
    have := h.fits.2
    omega
  rw [infoAddress]
  refine ⟨inside_offset g.state fit (by decide),?_⟩
  have pos : (b.state + BitVec.ofNat 64 (r.base + 128*i + 16)).toNat =
    b.state.toNat + (r.base + 128*i + 16) := offset_nat g.state fit (by decide)
  rw [pos]
  have := g.stateAlign
  have := h.fits.1
  omega

theorem trim_live (h : RingShape b r n (nodeData b m)) (g : Geometry p b) (v : View b mem m)
    (hi : i < r.capacity) : wordAt mem (infoWord b r i) = atWord m (infoWord b r i) := by
  have fit := h.fits.2
  have al := h.fits.1
  exact (v.arena g (infoAddress b r i) (by omega) (by omega)).value

theorem trimmed_eq (b : Buffers) (r : Ring) (n : Nat) (m : Bytes)
    {active : Nat → Bool} (lt : r.head < r.capacity)
    (live : ∀ i < r.capacity, active i = recordLive b r m i) :
    (nextHead active r.capacity r.head n,nextCount active r.capacity r.head n) =
    trimmed b r n m := by
  have same : (fun j => active (slot r.capacity r.head j)) =
      (fun j => recordLive b r m (slot r.capacity r.head j)) :=
    funext fun _ => live _ (Nat.mod_lt _ (by omega))
  unfold trimmed tidy nextHead nextCount removed
  rw [same]

end Quic.OnLossTimer.Registered

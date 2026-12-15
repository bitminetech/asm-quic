import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceTotal

namespace Quic.StreamAdvance.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes Heap readLE)
open Quic.RangesAdd (readWord)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.Put24.Contract (Profile)

variable {p : Buffers} {profile : Profile} {m t : Bytes} {k off : Nat}

def chunkPtr (p : Buffers) (off : Nat) := p.state + BitVec.ofNat 64 off

theorem chunkInside (g : Geometry profile p) (fit : off + 16 ≤ p.extent) :
    inside p.stateRegion (chunkPtr p off + 8) 8 := by
  rw [show chunkPtr p off + 8 = chunkPtr p (off+8) from field p off 8]
  exact inside_offset g.stateValid (show off+8+8 ≤ p.extent from fit) (by decide)

theorem View.le (v : View p t m) {i : Nat} (fit : i + 8 ≤ p.extent) :
    readLE t i 8 = readLE m i 8 :=
  StreamDropRx.readLE_agree fun j hj => v _ (by omega)

theorem sumBoundary (m : Bytes) (k off : Nat) :
    readWord m (k + 88) + BitVec.ofNat 64 (chunkSize m off) =
      BitVec.ofNat 64 (boundary k m off) := by
  rw [wordLE,boundary,BitVec.ofNat_add];rfl

theorem boundarySmall {n : Nat} {h : Heap m n} {rest : List Nat}
    (q : Queue h k (off :: rest)) : boundary k m off < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right _ _) q.capacity

theorem frontierLimit {w f : Address} {i : Nat} (small : i < 2^64)
    (eq : w = BitVec.ofNat 64 i) :
    (f.toNat < w.toNat) ↔ f.toNat < i := by
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

end Quic.StreamAdvance.Registered

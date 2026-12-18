import Proofs.QuicDerTimeFields
import Proofs.QuicDerTimeGrants
import Proofs.QuicDerTimeSaving

namespace Quic.DerTime.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)

structure Shape (x : Input) (n : Nat) : Prop where
  format : (x.tag = 23 ∧ n = 2) ∨ (x.tag = 24 ∧ n = 4)
  size : x.content.length = n+11
  last : x.content.getLast? = some 90

def offset (n i : Nat) := if i = 0 then 0 else n + (i-1)*2
def count (n i : Nat) := if i = 0 then n else 2
def piece (x : Input) (n i : Nat) := (x.content.drop (offset n i)).take (count n i)
def position (b : Buffers) (n i : Nat) := b.cursor + BitVec.ofNat 64 (offset n i)
def value (x : Input) (n i : Nat) := digits (piece x n i)

variable {b : Buffers} {x : Input} {n i j : Nat} {p : Profile} {m : Bytes}

theorem offset_step (n i : Nat) : offset n (i+1) = offset n i + count n i := by
  unfold offset count
  split <;> split <;> simp_all <;> omega

theorem position_step (b : Buffers) (n i : Nat) :
    position b n i + BitVec.ofNat 64 (count n i) = position b n (i+1) := by
  rw [position,position,offset_step,BitVec.ofNat_add,BitVec.add_assoc]

theorem field_step (p : Profile) (b : Buffers) (i : Nat) :
    b.field p i + 8 = b.field p (i+1) := by
  unfold Buffers.field
  rw [show 16+(i+1)*8 = (16+i*8)+8 by omega,show BitVec.ofNat 64 (16+i*8+8) = BitVec.ofNat 64 (16+i*8) + 8 by rw [BitVec.ofNat_add];rfl,BitVec.add_assoc]

theorem Shape.width (h : Shape x n) (i : Nat) : count n i = 2 ∨ count n i = 4 := by
  unfold count
  split
  · exact h.format.imp And.right And.right
  · exact Or.inl rfl

theorem Shape.room (h : Shape x n) (hi : i < 6) :
    offset n i + count n i < x.content.length := by
  have := h.size
  rw [←offset_step]
  unfold offset
  split <;> omega

theorem Shape.length (h : Shape x n) (hi : i < 6) : (piece x n i).length = count n i := by
  rw [piece,List.length_take,List.length_drop]
  have := h.room hi
  omega

theorem Shape.fits (h : Shape x n) (hi : i < 6) : (piece x n i).length ≤ 4 := by
  rw [h.length hi]
  have := h.width i
  omega

theorem Shape.reference (h : Shape x n) : Quic.DerTime.reference x = afterYear n x.content := by
  rw [parsed_eq]
  have := h.size
  have := h.last
  rcases h.format with ⟨tag,rfl⟩ | ⟨tag,rfl⟩ <;> simp [parsed,tag,header,h.size,h.last]

def assembled (n : Nat) (v : Nat → Address) : Result :=
  if v 0 = -1 then reject
  else fields (normalYear n (v 0).toNat) (v 1).toNat (v 2).toNat (v 3).toNat
    (v 4).toNat (v 5).toNat

theorem assembled_eq (h : Shape x n) :
    Quic.DerTime.reference x = assembled n (value x n) := by
  rw [h.reference]
  simp [afterYear,assembled,restFields,value,piece,offset,count,List.drop_drop]

def Parsed (p : Profile) (b : Buffers) (x : Input) (n i : Nat) (m : Bytes) :=
  ∀ j < i, wordAt m (b.field p j) = value x n j

theorem Parsed.next (a : Parsed p b x n i m) (g : Geometry p b) (hi : i < 6) :
    Parsed p b x n (i+1) (written m (b.field p i) (value x n i)) := by
  intro j hj
  by_cases eq : j = i
  · subst j; exact wordWritten _ _ _
  rw [wordPreserved,a j (by omega)]
  rw [g.fieldOffset hi,g.fieldOffset (by omega)]
  omega

end Quic.DerTime.Registered

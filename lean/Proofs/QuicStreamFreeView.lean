import Proofs.QuicStreamFreeFence
import Proofs.QuicStreamDropRxWords

namespace Quic.StreamFree.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.StreamDropRx (readLE_agree read_write_eq)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapFree.Registered (inside)

def wordAt (m : Bytes) (v : Address) := BitVec.ofNat 64 (readLE m v.toNat 8)
def written (m : Bytes) (v value : Address) := (Write.mk v.toNat 8 value.toNat).apply m
def cleared (m : Bytes) (v : Address) := (Write.mk v.toNat 4 0).apply m
def ptr (p : Buffers) (d : Nat) := p.state + BitVec.ofNat 64 d
def View (p : Buffers) (mem m : Bytes) : Prop := ∀ i < p.extent, stateBytes mem p i = m i

variable {p : Buffers} {prof : Profile} {mem m t : Bytes} {v w x : Address}

theorem wordWritten (m : Bytes) (v w : Address) : wordAt (written m v w) v = w := by
  have eq := read_write_eq m ⟨v.toNat,8,w.toNat⟩
  change readLE (written m v w) v.toNat 8 = w.toNat % 2^64 at eq
  rw [wordAt,eq,Nat.mod_eq_of_lt w.isLt,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem wordPreserved (m : Bytes) (v w x : Address)
    (apart : v.toNat+8 ≤ x.toNat ∨ x.toNat+8 ≤ v.toNat) :
    wordAt (written m v w) x = wordAt m x := by
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  unfold written Write.apply
  dsimp only
  rw [if_neg (by omega)]

theorem ptr_add (p : Buffers) (d i : Nat) : ptr p d + BitVec.ofNat 64 i = ptr p (d+i) := by
  rw [ptr, ptr, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Geometry.address (g : Geometry prof p) {d n : Nat} (fit : d + n ≤ p.extent)
    (pos : 0 < n) : (ptr p d).toNat = p.state.toNat + d :=
  offset_nat g.stateValid fit pos

theorem View.read (h : View p mem m) (g : Geometry prof p) {d : Nat} (fit : d + 8 ≤ p.extent) :
    wordAt mem (ptr p d) = BitVec.ofNat 64 (readLE m d 8) := by
  rw [wordAt,g.address fit (by decide)]
  apply congrArg (BitVec.ofNat 64)
  apply readLE_agree
  intro i hi
  rw [Nat.add_assoc]
  exact h _ (by omega)

theorem View.write (h : View p mem m) (g : Geometry prof p) {d n u : Nat}
    (fit : d + n ≤ p.extent) (pos : 0 < n) :
    View p ((Write.mk (ptr p d).toNat n u).apply mem) ((Write.mk d n u).apply m) := by
  intro i hi
  rw [g.address fit pos]
  change ((Write.mk (p.state.toNat + d) n u).apply mem) (p.state.toNat + i) = _
  simp only [Write.apply, Nat.add_le_add_iff_left, Nat.add_assoc, Nat.add_lt_add_iff_left,
    Nat.add_sub_add_left]
  split
  · rfl
  · exact h i hi

theorem View.word (h : View p mem m) (g : Geometry prof p) {d u : Nat}
    (fit : d + 8 ≤ p.extent) (bound : u < 2^64) :
    View p (written mem (ptr p d) (BitVec.ofNat 64 u)) ((Write.mk d 8 u).apply m) := by
  rw [written,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  exact h.write g fit (by decide)

theorem View.stack (h : View p mem m) (g : Geometry prof p)
    (fit : inside (p.stackRead prof) v 8) (u : Address) : View p (written mem v u) m := by
  intro i hi
  rw [← h i hi]
  unfold stateBytes written Write.apply
  dsimp only
  rw [if_neg]
  intro hit
  have valid : p.state.toNat + p.extent ≤ 2^64 := g.stateValid
  have nat := g.address (d := i) (n := 1) hi (by decide)
  apply g.stateApart _ List.mem_cons_self (ptr p i)
  · change p.state.toNat ≤ _ ∧ _ < p.state.toNat + p.extent
    rw [nat]
    omega
  · apply submem fit
    unfold Region.Contains
    rw [nat]
    exact hit

end Quic.StreamFree.Registered

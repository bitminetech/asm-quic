import Proofs.QuicStreamNewRoom
import Proofs.QuicStreamNewCallees
import Proofs.QuicStreamFreeCell

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill wordWritten_nat)
open Quic.StreamDropRx (readLE_agree read_write_eq)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {prof : Profile} {p : Buffers} {mem m t : Bytes} {l : Layout} {v w x : Address}
  {pick : Option Nat} {d : Nat}

def mutableAt (prof : Profile) (p : Buffers) (v : Address) :=
  p.stateRegion.Contains v ∨ (p.stackWrite prof).Contains v

theorem stack_covered (h : (p.stackWrite prof).Contains v) :
    (p.stackRead prof).Contains v := by
  exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (by
    simp only [Buffers.stackWrite, Buffers.stackRead]; omega)⟩

theorem Geometry.immutable (g : Geometry prof p) {r : Region} (code : r ∈ p.images prof)
    (hv : r.Contains v) : ¬ mutableAt prof p v := by
  rintro (state|stack)
  · exact g.stateApart r (List.mem_cons_of_mem _ code) v state hv
  · exact g.stackApart r code v (stack_covered stack) hv

theorem Geometry.text (g : Geometry prof p) (part : Part) {n : Nat}
    (lt : n < (part.region prof p).size) :
    ¬ mutableAt prof p ((part.region prof p).base + BitVec.ofNat 64 n) :=
  g.immutable (part.member prof p) (g.site part lt)

def ptr (p : Buffers) (d : Nat) := p.state + BitVec.ofNat 64 d
def View (p : Buffers) (mem m : Bytes) : Prop := ∀ i < p.extent, stateBytes mem p i = m i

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

theorem Geometry.stateWord (g : Geometry prof p) {d : Nat}
    (fit : d + 8 ≤ p.extent) : (ptr p d).toNat + 8 ≤ 2^64 :=
  (subvalid g.stateValid (g.state fit (by decide)))

theorem Geometry.stateAligned (g : Geometry prof p) {d : Nat}
    (fit : d + 8 ≤ p.extent) (align : d % 8 = 0) : (ptr p d).toNat % 8 = 0 := by
  rw [g.address fit (by decide)]
  have := g.aligned.1
  omega

theorem Geometry.baseNat (g : Geometry prof p) :
    (p.stackBase prof).toNat = p.sp.toNat - stackWritable prof := by
  have bound := g.stackNonWrapping
  have := p.sp.isLt
  simp only [Buffers.stackBase, BitVec.toNat_sub, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show stackWritable prof < 2^64 by omega)]
  omega

theorem Geometry.frameAddress (g : Geometry prof p) {d : Nat}
    (fit : d + 8 ≤ stackWritable prof + prof.stack) :
    (p.stackBase prof + BitVec.ofNat 64 d).toNat = p.sp.toNat - stackWritable prof + d := by
  rw [← g.baseNat]
  exact offset_nat g.stackValid fit (by decide)

structure Updated (p : Buffers) (before result final : Bytes) : Prop where
  view : View p result final
  outside : ∀ v : Address, ¬ p.stateRegion.Contains v → result v.toNat = before v.toNat

structure Cell (prof : Profile) (p : Buffers) (v : Address) : Prop where
  read : inside (p.stackRead prof) v 8
  write : inside (p.stackWrite prof) v 8
  fit : v.toNat + 8 ≤ 2^64
  aligned : v.toNat % 8 = 0

theorem Geometry.cell (g : Geometry prof p) (align : p.sp.toNat % 8 = 0)
    (even : stackWritable prof % 8 = 0) (fit : d + 8 ≤ stackWritable prof) (step : d % 8 = 0) :
    Cell prof p (p.stackBase prof + BitVec.ofNat 64 d) := by
  have bound : d + 8 ≤ stackWritable prof + prof.stack := by omega
  have r := g.frameRead bound (by decide)
  refine ⟨r,g.frameWrite fit (by decide),subvalid g.stackValid r,?_⟩
  rw [g.frameAddress bound]
  have := g.stackNonWrapping
  omega

theorem View.modify (h : View p mem m) (g : Geometry prof p) {u : Nat}
    (fit : d + 8 ≤ p.extent) (bound : u < 2^64) :
    Updated p mem (written mem (ptr p d) (BitVec.ofNat 64 u)) ((Write.mk d 8 u).apply m) := by
  refine ⟨h.word g fit bound, ?_⟩
  intro v away
  unfold written Write.apply
  dsimp only
  rw [if_neg]
  exact fun hit => away (submem (g.state fit (by decide)) hit)

def inCell (prof : Profile) (p : Buffers) :=
  p.stackBase prof + BitVec.ofNat 64 (prof.stack + localInput prof)

def outCell (prof : Profile) (p : Buffers) :=
  p.stackBase prof + BitVec.ofNat 64 (prof.stack + localOutput prof)

theorem Geometry.cells (g : Geometry prof p) (a : p.sp.toNat % 8 = 0) :
    Cell prof p (inCell prof p) ∧ Cell prof p (outCell prof p) :=
  ⟨g.cell a (by cases prof <;> decide) (by cases prof <;> decide) (by cases prof <;> decide),
   g.cell a (by cases prof <;> decide) (by cases prof <;> decide) (by cases prof <;> decide)⟩

theorem Geometry.order (g : Geometry prof p) :
    (p.stackBase prof).toNat + prof.stack ≤ (inCell prof p).toNat ∧
    (inCell prof p).toNat + 8 = (outCell prof p).toNat := by
  unfold inCell outCell
  rw [g.baseNat,g.frameAddress (by cases prof <;> decide),g.frameAddress (by cases prof <;> decide)]
  unfold localOutput
  omega

theorem View.readN (h : View p mem m) (g : Geometry prof p) {k : Nat}
    (fit : d + k ≤ p.extent) (pos : 0 < k) :
    readLE mem (ptr p d).toNat k = readLE m d k := by
  rw [g.address fit pos]
  apply readLE_agree
  intro i hi
  rw [Nat.add_assoc]
  exact h (d+i) (by omega)

end Quic.StreamNew.Registered

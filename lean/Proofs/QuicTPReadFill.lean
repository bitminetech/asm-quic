import Proofs.QuicTPReadScratch

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid subinside submem)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.Vget (relativeAddress)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem Remaining.segment (h : Remaining b m cur wire) : Segment b m cur b.stop wire :=
  ⟨h.start,Nat.le_refl _,h.stop,h.byte⟩

theorem Segment.done (h : Segment b m cur last wire) :
    last.toNat ≤ cur.toNat ↔ wire.length = 0 := by
  have := h.size
  omega

theorem Segment.distance (h : Segment b m cur last wire) :
    last - cur = BitVec.ofNat 64 wire.length := by
  have eq : cur + BitVec.ofNat 64 wire.length = last := by
    apply BitVec.eq_of_toNat_eq
    have bound := h.size
    exact (Quic.Copy.address_toNat cur wire.length (by omega)).trans bound
  rw [← eq,BitVec.add_comm,BitVec.add_sub_cancel]

theorem Segment.address (h : Segment b m cur last wire) (hi : i < (window wire).length) :
    inside b.input (relativeAddress cur i) 1 ∧
    m (relativeAddress cur i).toNat = (window wire)[i] := by
  have bound := h.size
  have lower := h.lower
  have upper := h.upper
  have small : i < wire.length := by rw [copy_size] at hi;omega
  have pos : (relativeAddress cur i).toNat = cur.toNat + i :=
    Quic.Copy.address_toNat _ _ (by omega)
  refine ⟨?_,?_⟩
  · simp only [inside,Buffers.input,pos];omega
  · rw [pos,h.byte i small,copy_byte]

theorem Segment.transfer (h : Segment b m cur last wire) (g : Geometry p b)
    (change : ScratchChange p b m t) : Segment b t cur last wire := by
  refine ⟨h.lower,h.upper,h.size,?_⟩
  intro i hi
  have valid := subvalid g.input h.inside_input
  have pos : (relativeAddress cur i).toNat = cur.toNat + i :=
    offset_nat valid (d := i) (w := 1) hi (by decide)
  have hit := offset_in g.input h.inside_input hi
  rw [← pos, change (relativeAddress cur i) (fun w => (g.inputProtected hit).2 (g.workspaceInside w)),pos,h.byte i hi]

/-- Only the bytes already copied are constrained. The decoder receives
    the count separately, so the unread end of the slot can be arbitrary. -/
structure Filled (p : Profile) (b : Buffers) (m t : Bytes) (wire : Wire) (n : Nat) : Prop where
  bound : n ≤ (window wire).length
  value : ∀ i (h : i < n), t (relativeAddress (b.slot p) i).toNat =
    (window wire)[i]'(Nat.lt_of_lt_of_le h bound)
  away : ∀ v : Address, ¬ (Region.mk (b.slot p) n).Contains v → t v.toNat = m v.toNat

theorem Filled.start (p : Profile) (b : Buffers) (m : Bytes) (wire : Wire) :
    Filled p b m m wire 0 := ⟨Nat.zero_le _,by simp,fun _ _ => rfl⟩

theorem Filled.change (h : Filled p b m t wire i) : ScratchChange p b m t := by
  apply ScratchChange.write _ h.away
  have max := h.bound
  rw [copy_size] at max
  simp only [inside]
  omega

theorem Filled.word (h : Filled p b m t wire i) {v : Address}
    (afterSlot : (b.slot p).toNat + 8 ≤ v.toNat) (fit : v.toNat + 8 ≤ 2^64) :
    wordAt t v = wordAt m v := by
  have max := h.bound
  rw [copy_size] at max
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro j hj
  have pos : (relativeAddress v j).toNat = v.toNat + j := Quic.Copy.address_toNat _ _ (by omega)
  rw [← pos]
  exact h.away _ (by simp only [Region.Contains,pos];omega)

theorem Filled.next (h : Filled p b m t wire i) (g : Geometry p b)
    (hi : i < (window wire).length)
    (wrote : u (relativeAddress (b.slot p) i).toNat = (window wire)[i])
    (other : ∀ v : Address, v ≠ relativeAddress (b.slot p) i → u v.toNat = t v.toNat) :
    Filled p b m u wire (i+1) := by
  have max : i < 8 := by rw [copy_size] at hi;omega
  have pos := (g.slot_part (i := i) (n := 1) (by omega) (by omega)).2
  refine ⟨hi,?_,?_⟩
  · intro j hj
    by_cases eq : j = i
    · subst j; exact wrote
    have earlier := (g.slot_part (i := j) (n := 1) (by omega) (by omega)).2
    have diff : relativeAddress (b.slot p) j ≠ relativeAddress (b.slot p) i := by
      intro same
      rw [same] at earlier
      omega
    rw [other _ diff,h.value _ (by omega)]
  · intro v outside
    simp only [Region.Contains] at outside
    have diff : v ≠ relativeAddress (b.slot p) i := by
      intro eq
      rw [eq,pos] at outside
      omega
    rw [other _ diff,h.away v (by simp only [Region.Contains];omega)]

theorem Filled.complete (h : Filled p b m t wire (window wire).length)
    {read : Quic.Equal.ByteMemory} (agree : ∀ v : Address, read v = (t v.toNat).toBitVec) :
    Stores read (b.slot p) (window wire) := by
  intro i hi
  rw [agree]
  exact congrArg UInt8.toBitVec (h.value i hi)

end Quic.TPRead.Registered

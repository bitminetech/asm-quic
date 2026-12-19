import Proofs.QuicTPReadFill

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid subinside submem)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.Vget (relativeAddress)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

theorem Segment.atIndex (h : Segment b m cur last wire) (hi : i < wire.length) :
    inside b.input (relativeAddress cur i) 1 ∧
    m (relativeAddress cur i).toNat = wire[i] := by
  have bound := h.size
  have lower := h.lower
  have upper := h.upper
  have small : i < wire.length := hi
  have pos : (relativeAddress cur i).toNat = cur.toNat + i :=
    Quic.Copy.address_toNat _ _ (by omega)
  refine ⟨?_,?_⟩
  · simp only [inside,Buffers.input,pos];omega
  · rw [pos,h.byte i small]

/-- A connection ID can be empty. Only its declared bytes may be read
    or written while staging the argument for the comparison. -/
structure StagedID (p : Profile) (b : Buffers) (m t : Bytes) (wire : Wire) (n : Nat) : Prop where
  limit : wire.length ≤ 20
  bound : n ≤ wire.length
  value : ∀ i (h : i < n), t (relativeAddress (b.slot p) i).toNat =
    wire[i]'(Nat.lt_of_lt_of_le h bound)
  away : ∀ v : Address, ¬ (Region.mk (b.slot p) n).Contains v → t v.toNat = m v.toNat

theorem StagedID.start (p : Profile) (b : Buffers) (m : Bytes) (wire : Wire) (limit : wire.length ≤ 20) :
    StagedID p b m m wire 0 := ⟨limit,Nat.zero_le _,by simp,fun _ _ => rfl⟩

theorem StagedID.change (h : StagedID p b m t wire i) : ScratchChange p b m t := by
  apply ScratchChange.write _ h.away
  have max := h.bound
  have := h.limit
  simp only [inside]
  omega

theorem StagedID.word (h : StagedID p b m t wire i) {v : Address}
    (apart : (b.slot p).toNat + 20 ≤ v.toNat ∨ v.toNat + 8 ≤ (b.slot p).toNat) (fit : v.toNat + 8 ≤ 2^64) :
    wordAt t v = wordAt m v := by
  have max := h.bound
  have := h.limit
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro j hj
  have pos : (relativeAddress v j).toNat = v.toNat + j := Quic.Copy.address_toNat _ _ (by omega)
  rw [← pos]
  exact h.away _ (by simp only [Region.Contains,pos];omega)

theorem StagedID.next (h : StagedID p b m t wire i) (g : Geometry p b)
    (hi : i < wire.length)
    (wrote : u (relativeAddress (b.slot p) i).toNat = wire[i])
    (other : ∀ v : Address, v ≠ relativeAddress (b.slot p) i → u v.toNat = t v.toNat) :
    StagedID p b m u wire (i+1) := by
  have max : i < 20 := Nat.lt_of_lt_of_le hi h.limit
  have pos := (g.slot_part (i := i) (n := 1) (by omega) (by omega)).2
  refine ⟨h.limit,hi,?_,?_⟩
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

theorem StagedID.complete (h : StagedID p b m t wire wire.length)
    {read : Quic.Equal.ByteMemory} (agree : ∀ v : Address, read v = (t v.toNat).toBitVec) :
    Stores read (b.slot p) wire := by
  intro i hi
  rw [agree]
  exact congrArg UInt8.toBitVec (h.value i hi)

end Quic.TPRead.Registered

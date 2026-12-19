import Proofs.QuicTPWriteWords
import Proofs.QuicTPWriteBounds

namespace Quic.TPWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamDropRx (read_write_eq)
open EthLib.Networking.Quic

variable {p : Profile} {b : Buffers} {m s t : Bytes} {x : Input}
    {i : Nat} {xs ys : List UInt8}

def SamePacket (b : Buffers) (s t : Bytes) :=
  ∀ j < 88, t ((b.answer + 8).toNat + j) = s ((b.answer + 8).toNat + j)

theorem packet.empty (h : i ≤ 88) (same : SamePacket b s t) : packet b s t i [] := by
  refine ⟨h, fun j hj => ?_⟩
  rw [same j hj]; simp

theorem packet.keep (h : packet b m s i xs) (same : SamePacket b s t) :
    packet b m t i xs :=
  ⟨h.1, fun j hj => (same j hj).trans (h.2 j hj)⟩

theorem packet.append (a : packet b m s i xs) (d : packet b s t (i+xs.length) ys) :
    packet b m t i (xs ++ ys) := by
  refine ⟨by rw [List.length_append,← Nat.add_assoc]; exact d.1, fun j hj => ?_⟩
  rw [d.2 j hj,a.2 j hj]
  by_cases l : j < i
  · rw [if_pos (by omega : j < i + xs.length),if_pos l,if_pos l]
  simp only [if_neg l]
  by_cases mid : j < i + xs.length
  · rw [if_pos mid,List.getElem?_append_left (by omega)]
  rw [if_neg mid,List.getElem?_append_right (by omega),Nat.sub_add_eq,
    List.getElem?_eq_none (show xs.length ≤ j-i by omega)]
  rfl

theorem packet.ofChange (fit : i + xs.length ≤ 88)
    (changed : ∀ j (h : j < xs.length), t ((b.answer + 8).toNat+i+j) = xs[j])
    (other : ∀ j < 88, j < i ∨ i + xs.length ≤ j →
      t ((b.answer + 8).toNat+j) = s ((b.answer + 8).toNat+j)) :
    packet b s t i xs := by
  refine ⟨fit, fun j hj => ?_⟩
  split
  · exact other _ hj (.inl (by assumption))
  · by_cases hit : j-i < xs.length
    · rw [List.getElem?_eq_getElem hit,← changed (j-i) hit, Nat.add_assoc,Nat.add_sub_of_le (by omega : i ≤ j)]
      rfl
    · rw [List.getElem?_eq_none (by omega)]
      exact other _ hj (.inr (by omega))

def byteWrite (m : Bytes) (v : Address) (u : UInt8) : Bytes :=
  fun j => if j = v.toNat then u else m j

theorem packet.byte (g : Geometry p b) (fit : i + 1 ≤ 88) (s : Bytes) (u : UInt8) :
    packet b s (byteWrite s ((b.answer + 8) + BitVec.ofNat 64 i) u) i [u] := by
  have pos : ((b.answer + 8) + BitVec.ofNat 64 i).toNat = (b.answer + 8).toNat+i :=
    offset_nat g.state fit (by decide)
  apply packet.ofChange fit
  · intro j h
    have : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    subst j
    simp only [byteWrite,pos,Nat.add_zero,if_true]; rfl
  · intro j hj h
    change j < i ∨ i+1 ≤ j at h
    rw [byteWrite,pos,if_neg (by omega)]

theorem Geometry.apartPacket (g : Geometry p b) {v : Address} {n : Nat}
    (scope : inside b.output v n ∨ inside (b.scratch p) v n)
    {j : Nat} (hj : j < 88) :
    ¬ (v.toNat ≤ (b.answer + 8).toNat+j ∧ (b.answer + 8).toNat+j < v.toNat+n) := by
  have pos : ((b.answer + 8) + BitVec.ofNat 64 j).toNat = (b.answer + 8).toNat+j :=
    offset_nat g.state (d := j) (w := 1) hj (by decide)
  have hit : b.arena.Contains ((b.answer + 8) + BitVec.ofNat 64 j) := by
    simp only [Region.Contains,Buffers.arena,pos]
    omega
  intro atByte
  have cell : (Region.mk v n).Contains ((b.answer + 8) + BitVec.ofNat 64 j) := by
    simp only [Region.Contains,pos]
    exact atByte
  rcases scope with output|stack
  · exact g.outputApart (r := b.arena) (by simp) _ (submem output cell) hit
  · exact g.stateApart (r := b.stack p) (by simp) _ hit
      (submem (Geometry.scratchStack p b) (submem stack cell))

theorem SamePacket.store (g : Geometry p b) {v : Address}
    (scope : inside b.output v 8 ∨ inside (b.scratch p) v 8) (s : Bytes) (w : Address) :
    SamePacket b s (written s v w) := by
  intro j hj
  exact if_neg (g.apartPacket scope hj)

theorem packet.answer (g : Geometry p b) (h : packet b m s 0 xs)
    (valid : Valid x) (ref : reference x valid = xs) :
    outcome b m (written s b.answer (BitVec.ofNat 64 xs.length)) x := by
  subst xs
  refine ⟨valid,h.keep (SamePacket.store g (.inl (by simp [inside,Buffers.output])) _ _),?_⟩
  have small : (reference x valid).length < 2^64 := by have := h.1; omega
  have eq := read_write_eq s ⟨b.answer.toNat,8,(BitVec.ofNat 64 (reference x valid).length).toNat⟩
  refine eq.trans ?_
  simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

end Quic.TPWrite.Registered

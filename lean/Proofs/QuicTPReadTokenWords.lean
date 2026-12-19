import Proofs.QuicTPReadTokenStore
import Proofs.QuicOnOpenStreamResults

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved subvalid)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Profile} {b : Buffers} {m s t u : Bytes} {cur last src dst : Address}
    {wire v : Wire} {q : Pending} {slots : List (Nat × Address)}

theorem Installed.segment (h : Installed p b m s slots) (g : Geometry p b)
    (seg : Segment b m cur last v) : Segment b s cur last v := by
  refine ⟨seg.lower,seg.upper,seg.size,?_⟩
  intro i hi
  have valid := subvalid g.input seg.inside_input
  have pos : (cur + BitVec.ofNat 64 i).toNat = cur.toNat + i :=
    offset_nat valid (d := i) (w := 1) hi (by decide)
  have hit := offset_in g.input seg.inside_input hi
  rw [← pos,h.input g hit,pos,seg.byte i hi]

theorem Segment.tokenParts (seg : Segment b m cur last v) (size : v.length = 16) :
    inside b.input cur 8 ∧ inside b.input (cur+8) 8 := by
  have pos : (cur+8).toNat = cur.toNat + 8 :=
    Quic.Copy.address_toNat cur 8 (by have := seg.size;omega)
  have both := seg.inside_input
  simp only [inside,pos] at both ⊢
  omega

theorem wordBytes (eq : wordAt t dst = wordAt s src) :
    ∀ i < 8, t (dst.toNat+i) = s (src.toNat+i) := by
  apply Quic.OnOpenStream.sameBytes
  have bound (n : Bytes) (a : Address) : readLE n a.toNat 8 < 2^64 :=
    Quic.StreamDropRx.readLE_bound _ _ _
  simpa only [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (bound _ _)] using congrArg BitVec.toNat eq

theorem pairBytes (fit : dst.toNat+16 ≤ 2^64) (valid : src.toNat+16 ≤ 2^64)
    (lo : u = written s dst (wordAt m src))
    (hi : t = written u (dst+8) (wordAt m (src+8))) :
    (∀ x : Address, ¬ (Region.mk dst 16).Contains x → t x.toNat = s x.toNat) ∧
    ∀ i < 16, t (dst.toNat+i) = m (src.toNat+i) := by
  have a : (dst+8).toNat = dst.toNat+8 := Quic.Copy.address_toNat dst 8 (by omega)
  have b : (src+8).toNat = src.toNat+8 := Quic.Copy.address_toNat src 8 (by omega)
  constructor
  · intro x away
    simp only [Region.Contains] at away
    have miss : ¬ (dst.toNat ≤ x.toNat ∧ x.toNat < dst.toNat+8) := by omega
    have miss' : ¬ ((dst+8).toNat ≤ x.toNat ∧ x.toNat < (dst+8).toNat+8) := by omega
    simp only [hi,lo,written,Quic.HeapAlloc.Write.apply,if_neg miss',if_neg miss]
  · intro i hi'
    by_cases first : i < 8
    · have eq : wordAt t dst = wordAt m src := by
        rw [hi,wordPreserved _ _ _ _ (by omega),lo,wordWritten]
      exact wordBytes eq i first
    · have eq : wordAt t (dst+8) = wordAt m (src+8) := by rw [hi,wordWritten]
      have bytes := wordBytes eq (i-8) (by omega)
      rwa [a,b,Nat.add_assoc,Nat.add_assoc,Nat.add_sub_of_le (by omega : 8 ≤ i)] at bytes

theorem tokenPair (g : Geometry p b) (seg : Segment b s cur last v) (size : v.length = 16)
    (lo : u = written s (tokenBase p b) (wordAt s cur))
    (hi : t = written u (tokenBase p b+8) (wordAt s (cur+8))) :
    TokenChange p b s t ∧ tokenValue p b t = v := by
  have ok := seg.inside_input
  rw [size] at ok
  obtain ⟨outside,data⟩ := pairBytes (subvalid g.scratch g.tokenWritable) (subvalid g.input ok) lo hi
  refine ⟨outside,List.ext_getElem (by simp [tokenValue,octets,size]) ?_⟩
  intro i hi hj
  simp only [tokenValue,octets,List.getElem_map,List.getElem_range,← g.tokenPos]
  exact (data i (by omega)).trans (seg.byte i hj)

end Quic.TPRead.Registered

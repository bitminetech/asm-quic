import Proofs.QuicDerSigPutRISCV64Finish

namespace Quic.DerSigPut.RISCV64
open Quic.Baseline (Address Region)
open Quic.DerIntPut (Access address region event readAt writeAt contains_address fits_address Inside)
open Quic.Put24.Contract (Load)

def Safe (p : Public) (e : Access) : Prop :=
  ((region p.entry fetchBytes.length).Contains e.pc ∨
    (region p.integerEntry (Quic.DerIntPut.imageExtent .linuxRV)).Contains e.pc) ∧
  AllowedRead .linuxRV p e.read ∧ AllowedWrite .linuxRV p e.write ∧
  e.pc ∈ registered.ordinary p

theorem localSafe {p : Public} (g : Geometry .linuxRV p fetchBytes.length)
    (off : Nat) (bound : off < 74) (ordinary : off ∈ offsetsRISCV64)
    (rd wr : Option (Address × Nat))
    (reads : AllowedRead .linuxRV p rd) (writes : AllowedWrite .linuxRV p wr) :
    Safe p (event p.entry off rd wr) :=
  ⟨.inl (contains_address g.codeValid.1 bound), reads, writes,
    List.mem_append_left _ (List.mem_map.mpr ⟨off, ordinary, rfl⟩)⟩

theorem readStackSafe {p : Public} (g : Geometry .linuxRV p fetchBytes.length)
    (off width : Nat) (bound : off < 48) (fit : off + width ≤ 48) :
    AllowedRead .linuxRV p (some (address (p.stackBase .linuxRV) off, width)) := by
  exact .inr (fits_address g.stackValid bound fit)

theorem writeStackSafe {p : Public} (g : Geometry .linuxRV p fetchBytes.length)
    (off width : Nat) (bound : off < 48) (fit : off + width ≤ 48) :
    AllowedWrite .linuxRV p (some (address (p.stackBase .linuxRV) off, width)) := by
  exact .inr (.inr (fits_address g.stackValid bound fit))

private theorem insideShift {base a : Address} {size off sub w : Nat}
    (valid : (region base size).Valid) (bound : off < size) (fit : off + sub ≤ size)
    (h : Inside (region (address base off) sub) a w) :
    Inside (region base size) a w := by
  change (address base off).toNat ≤ a.toNat ∧ a.toNat + w ≤ (address base off).toNat + sub at h
  rw [Quic.DerIntPut.address_nat valid bound] at h
  change base.toNat ≤ a.toNat ∧ a.toNat + w ≤ base.toNat + size
  omega

theorem innerSafe {p : Public} (g : Geometry .linuxRV p fetchBytes.length)
    (second : Bool) (ret : Nat) (valueBound : p.r.bytes ≤ 35)
    (skip : (integerKey .linuxRV p second ret).skip < 32)
    (inner : Quic.DerIntPut.EntryGeometry .linuxRV (integerKey .linuxRV p second ret))
    (e : Access) (member : e ∈ Quic.DerIntPut.traceRV (integerKey .linuxRV p second ret)) :
    Safe p e := by
  let q := integerKey .linuxRV p second ret
  have ⟨pc, rd, wr, ordinary⟩ := Quic.DerIntPut.RISCV64.traceSafe q inner skip e member
  refine ⟨.inr ?_, ?_, ?_, List.mem_append_right _ ordinary⟩
  · exact pc
  · cases hr : e.read with
    | none => trivial
    | some access =>
      obtain ⟨a,w⟩ := access
      rw [hr] at rd
      rcases rd with hs | hs
      · left
        cases second
        · exact insideShift g.valuesValid.1 (show 0 < 64 by decide) (show 0 + 32 ≤ 64 by decide) hs
        · exact insideShift g.valuesValid.1 (show 32 < 64 by decide) (show 32 + 32 ≤ 64 by decide) hs
      · right
        change (p.stackBase .linuxRV).toNat ≤ a.toNat ∧ a.toNat + w ≤ (p.stackBase .linuxRV).toNat + 48
        change (p.stackBase .linuxRV).toNat ≤ a.toNat ∧ a.toNat + w ≤ (p.stackBase .linuxRV).toNat + 0 at hs
        omega
  · cases hw : e.write with
    | none => trivial
    | some access =>
      obtain ⟨a,w⟩ := access
      rw [hw] at wr
      rcases wr with hd | hc
      · left
        cases second
        · exact insideShift g.valuesValid.2.1 (show 2 < 72 by decide) (show 2 + 35 ≤ 72 by decide) hd
        · exact insideShift g.valuesValid.2.1 (show 2 + p.r.bytes < 72 by omega)
            (show 2 + p.r.bytes + 35 ≤ 72 by omega) hd
      · right
        right
        cases second
        · exact insideShift g.stackValid (show 24 < 48 by decide) (show 24 + 8 ≤ 48 by decide) hc
        · exact insideShift g.stackValid (show 32 < 48 by decide) (show 32 + 8 ≤ 48 by decide) hc

theorem prefixSafe {p : Public} (g : Geometry .linuxRV p fetchBytes.length)
    (e : Access) (mem : e ∈ startTrace p.entry (p.stackBase .linuxRV)) : Safe p e := by
  simp only [startTrace, Quic.DerIntPut.sites, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localSafe g 0 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 2 (by decide) (by decide) _ _ trivial (writeStackSafe g 40 8 (by decide) (by decide))
  · exact localSafe g 4 (by decide) (by decide) _ _ trivial (writeStackSafe g 0 8 (by decide) (by decide))
  · exact localSafe g 6 (by decide) (by decide) _ _ trivial (writeStackSafe g 8 8 (by decide) (by decide))
  · exact localSafe g 8 (by decide) (by decide) _ _ trivial (writeStackSafe g 16 8 (by decide) (by decide))
  · exact localSafe g 10 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 12 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 14 (by decide) (by decide) _ _ trivial trivial

theorem middleSafe {p : Public} (g : Geometry .linuxRV p fetchBytes.length)
    (e : Access) (mem : e ∈ middleTrace p.entry (p.stackBase .linuxRV)) : Safe p e := by
  simp only [middleTrace, Quic.DerIntPut.sites, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localSafe g 18 (by decide) (by decide) _ _ (readStackSafe g 0 8 (by decide) (by decide)) trivial
  · exact localSafe g 20 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 24 (by decide) (by decide) _ _ (readStackSafe g 8 8 (by decide) (by decide)) trivial
  · exact localSafe g 26 (by decide) (by decide) _ _ (readStackSafe g 24 8 (by decide) (by decide)) trivial
  · exact localSafe g 28 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 30 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 32 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 34 (by decide) (by decide) _ _ trivial trivial

theorem finishSafe {p : Public} (g : Geometry .linuxRV p fetchBytes.length)
    (e : Access) (mem : e ∈ finishTrace p.entry (p.stackBase .linuxRV) p.dst p.written) : Safe p e := by
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localSafe g 38 (by decide) (by decide) _ _ (readStackSafe g 24 8 (by decide) (by decide)) trivial
  · exact localSafe g 40 (by decide) (by decide) _ _ (readStackSafe g 32 8 (by decide) (by decide)) trivial
  · exact localSafe g 42 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 44 (by decide) (by decide) _ _ (readStackSafe g 8 8 (by decide) (by decide)) trivial
  · exact localSafe g 46 (by decide) (by decide) _ _ trivial trivial
  · have w := fits_address g.valuesValid.2.1 (show 0 < 72 by decide) (show 0 + 1 ≤ 72 by decide)
    rw [Quic.DerIntPut.address_zero] at w
    exact localSafe g 50 (by decide) (by decide) _ _ trivial (.inl w)
  · exact localSafe g 54 (by decide) (by decide) _ _ trivial (.inl (fits_address g.valuesValid.2.1 (show 1 < 72 by decide) (show 1 + 1 ≤ 72 by decide)))
  · exact localSafe g 58 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 60 (by decide) (by decide) _ _ (readStackSafe g 16 8 (by decide) (by decide)) trivial
  · exact localSafe g 62 (by decide) (by decide) _ _ trivial (.inr (.inl (by unfold Inside Public.writtenWord region; simp)))
  · exact localSafe g 64 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 66 (by decide) (by decide) _ _ (readStackSafe g 40 8 (by decide) (by decide)) trivial
  · exact localSafe g 68 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 70 (by decide) (by decide) _ _ trivial trivial

end Quic.DerSigPut.RISCV64

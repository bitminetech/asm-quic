import Proofs.QuicDerSigPutX86_64Ready

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.DerIntPut (Access address region event readAt writeAt contains_address fits_address Inside)
open Quic.Put24.Contract (Load)

def Safe (os : OS) (p : Public) (e : Access) : Prop :=
  ((region p.entry imageX86_64.length).Contains e.pc ∨
    (region p.integerEntry (Quic.DerIntPut.imageExtent os.profile)).Contains e.pc) ∧
  AllowedRead os.profile p e.read ∧ AllowedWrite os.profile p e.write ∧
  e.pc ∈ (registered os).ordinary p

theorem localSafe {os : OS} {p : Public} (g : Geometry os.profile p imageX86_64.length)
    (off : Nat) (bound : off < 105) (ordinary : off ∈ offsetsX86_64)
    (rd wr : Option (Address × Nat))
    (reads : AllowedRead os.profile p rd) (writes : AllowedWrite os.profile p wr) :
    Safe os p (event p.entry off rd wr) :=
  ⟨.inl (contains_address g.codeValid.1 bound), reads, writes,
    List.mem_append_left _ (List.mem_map.mpr ⟨off, ordinary, rfl⟩)⟩

theorem readStackSafe {os : OS} {p : Public} (g : Geometry os.profile p imageX86_64.length)
    (off width : Nat) (bound : off < 56) (fit : off + width ≤ 56) :
    AllowedRead os.profile p (some (address (p.stackBase os.profile) off, width)) := by
  cases os <;> exact .inr (fits_address g.stackValid bound fit)

theorem writeStackSafe {os : OS} {p : Public} (g : Geometry os.profile p imageX86_64.length)
    (off width : Nat) (bound : off < 48) (fit : off + width ≤ 48) :
    AllowedWrite os.profile p (some (address (p.stackBase os.profile) off, width)) := by
  have valid : (region (p.stackBase os.profile) 56).Valid := by cases os <;> exact g.stackValid
  have small := regionSub (offset := 0) (size := 48) valid (by decide) (by decide)
  rw [Quic.DerIntPut.address_zero] at small
  cases os <;> exact .inr (.inr (fits_address small bound fit))

private theorem insideShift {base a : Address} {size off sub w : Nat}
    (valid : (region base size).Valid) (bound : off < size) (fit : off + sub ≤ size)
    (h : Inside (region (address base off) sub) a w) :
    Inside (region base size) a w := by
  change (address base off).toNat ≤ a.toNat ∧ a.toNat + w ≤ (address base off).toNat + sub at h
  rw [Quic.DerIntPut.address_nat valid bound] at h
  change base.toNat ≤ a.toNat ∧ a.toNat + w ≤ base.toNat + size
  omega

theorem innerSafe {os : OS} {p : Public} (g : Geometry os.profile p imageX86_64.length)
    (second : Bool) (ret : Nat) (valueBound : p.r.bytes ≤ 35)
    (skip : (integerKey os.profile p second ret).skip < 32)
    (inner : Quic.DerIntPut.EntryGeometry os.profile (integerKey os.profile p second ret))
    (e : Access) (member : e ∈ Quic.DerIntPut.traceX86 (integerKey os.profile p second ret)) :
    Safe os p e := by
  let q := integerKey os.profile p second ret
  have ⟨pc, rd, wr, ordinary⟩ := Quic.DerIntPut.X86_64.traceSafe os q inner skip e member
  refine ⟨.inr ?_, ?_, ?_, List.mem_append_right _ ordinary⟩
  · cases os <;> exact pc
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
        cases os <;> cases second <;>
          change (p.stackBase _).toNat ≤ a.toNat ∧ a.toNat + w ≤ (p.stackBase _).toNat + 56
        all_goals
          change (p.stackBase _).toNat ≤ a.toNat ∧ a.toNat + w ≤ (p.stackBase _).toNat + 8 at hs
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
        have valid : (region (p.stackBase os.profile) 56).Valid := by cases os <;> exact g.stackValid
        have small := regionSub (offset := 0) (size := 48) valid (by decide) (by decide)
        rw [Quic.DerIntPut.address_zero] at small
        cases os <;> cases second <;> exact insideShift small (by decide) (by decide) hc

theorem prefixSafe {os : OS} {p : Public} (g : Geometry os.profile p imageX86_64.length)
    (e : Access) (mem : e ∈ startTrace p.entry (p.stackBase os.profile)) : Safe os p e := by
  simp only [startTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localSafe g 0 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 4 (by decide) (by decide) _ _ trivial (writeStackSafe g 8 8 (by decide) (by decide))
  · exact localSafe g 8 (by decide) (by decide) _ _ trivial (writeStackSafe g 16 8 (by decide) (by decide))
  · exact localSafe g 13 (by decide) (by decide) _ _ trivial (writeStackSafe g 24 8 (by decide) (by decide))
  · exact localSafe g 18 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 22 (by decide) (by decide) _ _ trivial trivial
  · have w := writeStackSafe g 0 8 (by decide) (by decide)
    rw [Quic.DerIntPut.address_zero] at w
    exact localSafe g 27 (by decide) (by decide) _ _ trivial w

theorem middleSafe {os : OS} {p : Public} (g : Geometry os.profile p imageX86_64.length)
    (e : Access) (mem : e ∈ middleTrace p.entry (p.stackBase os.profile)) : Safe os p e := by
  simp only [middleTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localSafe g 32 (by decide) (by decide) _ _ (readStackSafe g 8 8 (by decide) (by decide)) trivial
  · exact localSafe g 36 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 40 (by decide) (by decide) _ _ (readStackSafe g 16 8 (by decide) (by decide)) trivial
  · exact localSafe g 45 (by decide) (by decide) _ _ (readStackSafe g 32 8 (by decide) (by decide)) trivial
  · exact localSafe g 50 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 55 (by decide) (by decide) _ _ trivial trivial
  · have w := writeStackSafe g 0 8 (by decide) (by decide)
    rw [Quic.DerIntPut.address_zero] at w
    exact localSafe g 60 (by decide) (by decide) _ _ trivial w

theorem finishSafe {os : OS} {p : Public} (g : Geometry os.profile p imageX86_64.length)
    (e : Access) (mem : e ∈ finishTrace p.entry (p.stackBase os.profile) p.dst p.written) : Safe os p e := by
  simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact localSafe g 65 (by decide) (by decide) _ _ (readStackSafe g 32 8 (by decide) (by decide)) trivial
  · exact localSafe g 70 (by decide) (by decide) _ _ (readStackSafe g 40 8 (by decide) (by decide)) trivial
  · exact localSafe g 75 (by decide) (by decide) _ _ (readStackSafe g 16 8 (by decide) (by decide)) trivial
  · have w := fits_address g.valuesValid.2.1 (show 0 < 72 by decide) (show 0 + 1 ≤ 72 by decide)
    rw [Quic.DerIntPut.address_zero] at w
    exact localSafe g 80 (by decide) (by decide) _ _ trivial (.inl w)
  · exact localSafe g 83 (by decide) (by decide) _ _ trivial (.inl (fits_address g.valuesValid.2.1 (show 1 < 72 by decide) (show 1 + 1 ≤ 72 by decide)))
  · exact localSafe g 86 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 90 (by decide) (by decide) _ _ (readStackSafe g 24 8 (by decide) (by decide)) trivial
  · have w := fits_address g.valuesValid.2.2 (show 0 < 8 by decide) (show 0 + 8 ≤ 8 by decide)
    rw [Quic.DerIntPut.address_zero] at w
    exact localSafe g 95 (by decide) (by decide) _ _ trivial (.inr (.inl w))
  · exact localSafe g 98 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 100 (by decide) (by decide) _ _ trivial trivial
  · exact localSafe g 104 (by decide) (by decide) _ _ (readStackSafe g 48 8 (by decide) (by decide)) trivial

end Quic.DerSigPut.X86_64

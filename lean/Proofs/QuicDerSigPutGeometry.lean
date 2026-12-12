import Expected.QuicDerSigPutLinked
import Proofs.QuicDerSigPutReference

namespace Quic.DerSigPut

open Quic.Baseline
open Quic.DerIntPut (address address_nat region contains_subregion contains_mono)
open Quic.Put24.Contract (Profile)

theorem disjointSymm {r s : Region} (h : r.Disjoint s) : s.Disjoint r :=
  fun a sa ra => h a ra sa

theorem regionSub {base : Address} {length offset size : Nat}
    (valid : (region base length).Valid) (start : offset < length)
    (fits : offset + size ≤ length) : (region (address base offset) size).Valid := by
  unfold Region.Valid region at *
  dsimp only at *
  rw [address_nat valid start]
  omega

theorem stackBaseNat {p : Public} {profile : Profile} {size : Nat}
    (geo : Geometry profile p size) :
    (p.stackBase profile).toNat = p.sp.toNat - stackBytes profile := by
  unfold Public.stackBase
  rw [BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat]
    cases profile <;> rfl
  · change (BitVec.ofNat 64 (stackBytes profile)).toNat ≤ p.sp.toNat
    rw [BitVec.toNat_ofNat]
    cases profile <;> exact geo.stackNonWrapping

theorem geometryValueSources {p : Public} {profile : Profile} {size : Nat}
    (geo : Geometry profile p size) :
    p.destination.Disjoint p.source ∧ p.writtenWord.Disjoint p.source ∧
      (p.stack profile).Disjoint p.source := by
  exact ⟨geo.privateWritable _ (by simp) _ (by simp),
    geo.privateWritable _ (by simp) _ (by simp),
    geo.privateWritable _ (by simp) _ (by simp)⟩

theorem integerSourceFits {p : Public} {profile : Profile} {size : Nat}
    (geo : Geometry profile p size) (second : Bool) (ret : Nat) :
    let inner := integerKey profile p second ret
    (region inner.src 32).Valid ∧
      ∀ a, (region inner.src 32).Contains a → p.source.Contains a := by
  cases second <;> dsimp only [integerKey]
  · exact ⟨regionSub geo.valuesValid.1 (by decide) (by decide),
      fun _ => contains_subregion geo.valuesValid.1 (by decide) (by decide)⟩
  · exact ⟨regionSub geo.valuesValid.1 (by decide) (by decide),
      fun _ => contains_subregion geo.valuesValid.1 (by decide) (by decide)⟩

theorem integerDestinationFits {p : Public} {profile : Profile} {size : Nat}
    (geo : Geometry profile p size) (firstSize : p.r.bytes ≤ 35)
    (second : Bool) (ret : Nat) :
    let inner := integerKey profile p second ret
    (region inner.dst 35).Valid ∧
      ∀ a, (region inner.dst 35).Contains a → p.destination.Contains a := by
  have fits : (2 + if second then p.r.bytes else 0) + 35 ≤ 72 := by
    cases second <;> simp <;> omega
  have start : (2 + if second then p.r.bytes else 0) < 72 := by omega
  exact ⟨regionSub geo.valuesValid.2.1 start fits,
    fun _ => contains_subregion geo.valuesValid.2.1 start fits⟩

theorem integerCountFits {p : Public} {profile : Profile} {size : Nat}
    (geo : Geometry profile p size) (second : Bool) (ret : Nat) :
    let inner := integerKey profile p second ret
    (region inner.written 8).Valid ∧
      ∀ a, (region inner.written 8).Contains a → (p.stackWritable profile).Contains a := by
  have valid : (p.stackWritable profile).Valid := by
    have stack := geo.stackValid
    unfold Public.stackWritable Public.stack Region.Valid region at *
    dsimp only at *
    omega
  cases profile <;> cases second <;> (
    exact ⟨regionSub valid (by decide) (by decide),
      fun _ => contains_subregion valid (by decide) (by decide)⟩)

theorem stackWritableInside {profile : Profile} {p : Public} {a : Address} :
    (p.stackWritable profile).Contains a → (p.stack profile).Contains a :=
  contains_mono (by omega)

theorem integerGeometry {profile : Profile} {p : Public} {size : Nat}
    (geo : Geometry profile p size) (firstSize : p.r.bytes ≤ 35)
    (second : Bool) (ret : Nat)
    (returnFits : ret + Quic.DerIntPut.returnWidth profile ≤ size)
    (stackAligned : (p.stackBase profile).toNat % 8 = 0) :
    Quic.DerIntPut.EntryGeometry profile (integerKey profile p second ret) := by
  let q := integerKey profile p second ret
  obtain ⟨sourceValid, sourceInside⟩ := integerSourceFits geo second ret
  obtain ⟨dstValid, dstInside⟩ := integerDestinationFits geo firstSize second ret
  obtain ⟨countValid, countInside⟩ := integerCountFits geo second ret
  have dstSource := (geometryValueSources geo).1
  have stackSource := (geometryValueSources geo).2.2
  have dstStack := geo.outputDisjoint.2.1
  have dstImage := geo.privateWritable p.destination (by simp)
    (region p.integerEntry (Quic.DerIntPut.imageExtent profile)) (by simp)
  have dstWrapper := geo.privateWritable p.destination (by simp) (region p.entry size) (by simp)
  have stackImage := geo.privateWritable (p.stack profile) (by simp)
    (region p.integerEntry (Quic.DerIntPut.imageExtent profile)) (by simp)
  have stackWrapper := geo.privateWritable (p.stack profile) (by simp) (region p.entry size) (by simp)
  have stackFits : profile.stack ≤ stackBytes profile + entryReturnBytes profile := by
    cases profile <;> decide
  have stackValid : (region q.stack profile.stack).Valid := by
    have bound := geo.stackValid
    change (p.stackBase profile).toNat + profile.stack ≤ 2^64
    change (p.stackBase profile).toNat + (stackBytes profile + entryReturnBytes profile) ≤ 2^64 at bound
    omega
  have retStart : ret < size := by cases profile <;> simp_all [Quic.DerIntPut.returnWidth] <;> omega
  have retValid : (region q.returnPC (Quic.DerIntPut.returnWidth profile)).Valid :=
    regionSub geo.codeValid.1 retStart returnFits
  have retInside a :
      (region q.returnPC (Quic.DerIntPut.returnWidth profile)).Contains a →
        (region p.entry size).Contains a :=
    contains_subregion geo.codeValid.1 retStart returnFits
  have stkInside a : (region q.stack profile.stack).Contains a → (p.stack profile).Contains a := by
    apply contains_mono
    cases profile <;> decide
  let countOffset := match profile with
    | .linuxX86 | .windowsX86 | .macosX86 => if second then 40 else 32
    | .linuxRV => if second then 32 else 24
    | _ => if second then 48 else 40
  have offsetBounds : profile.stack ≤ countOffset ∧ countOffset % 8 = 0 ∧
      countOffset < stackBytes profile + entryReturnBytes profile := by
    cases profile <;> cases second <;> decide
  have countNat : q.written.toNat = (p.stackBase profile).toNat + countOffset :=
    address_nat geo.stackValid offsetBounds.2.2
  have alignCount : q.written.toNat % 8 = 0 := by
    rw [countNat]
    have aligned := offsetBounds.2.1
    omega
  have countNoStack : (region q.written 8).Disjoint (region q.stack profile.stack) := by
    intro a wa sa
    change q.written.toNat ≤ a.toNat ∧ a.toNat < q.written.toNat + 8 at wa
    change (p.stackBase profile).toNat ≤ a.toNat ∧
      a.toNat < (p.stackBase profile).toNat + profile.stack at sa
    rw [countNat] at wa
    have fits := offsetBounds.1
    omega
  exact ⟨sourceValid, dstValid, countValid, stackValid, geo.codeValid.2.1, retValid, alignCount,
    fun a ha hs => dstSource a (dstInside a ha) (sourceInside a hs),
    fun a ha hw => dstStack a (dstInside a ha) (stackWritableInside (countInside a hw)),
    fun a ha hs => dstStack a (dstInside a ha) (stkInside a hs),
    fun a ha hi => dstImage a (dstInside a ha) hi,
    fun a ha hr => dstWrapper a (dstInside a ha) (retInside a hr),
    fun a ha hs => stackSource a (stackWritableInside (countInside a ha)) (sourceInside a hs),
    countNoStack,
    fun a ha hi => stackImage a (stackWritableInside (countInside a ha)) hi,
    fun a ha hr => stackWrapper a (stackWritableInside (countInside a ha)) (retInside a hr)⟩

end Quic.DerSigPut

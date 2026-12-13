import Proofs.QuicDerSigGetARM64Call

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address Region)
open Quic.DerIntGet (address region add_toNat callReturn)
open Quic.Put24.Contract (Load)

private theorem containedAt {b a : Address} {offset size limit : Nat}
    (valid : (region b limit).Valid) (fits : offset + size ≤ limit) (nonempty : 0 < size)
    (h : (region (address b offset) size).Contains a) : (region b limit).Contains a := by
  have base := add_toNat b valid (by omega : offset < limit)
  change (address b offset).toNat ≤ a.toNat ∧ a.toNat < (address b offset).toNat + size at h
  change b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + limit
  omega

private theorem validAt {b : Address} {offset size limit : Nat}
    (valid : (region b limit).Valid) (fits : offset + size ≤ limit) (nonempty : 0 < size) :
    (region (address b offset) size).Valid := by
  have base := add_toNat b valid (by omega : offset < limit)
  change b.toNat + limit ≤ 2^64 at valid
  change (address b offset).toNat + size ≤ 2^64
  omega

private theorem alignedAt {b : Address} {delta : Nat} (h : b.toNat % 8 = 0)
    (d : delta % 8 = 0) : (address b delta).toNat % 8 = 0 := by
  rw [address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), h, d]

theorem frameBaseAligned {sp : Address} (aligned : sp.toNat % 16 = 0) :
    (sp - 80).toNat % 16 = 0 := by
  change (sp - 80#64).toNat % 16 = 0
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  change (2^64 - 80 + sp.toNat) % 16 = _
  rw [Nat.add_mod, aligned]

def integerPublic (p : Public) (continuation : Address) (start scalarOffset : Nat) :
    Quic.DerIntGet.Public :=
  let frame := p.sp - 80
  ⟨p.integerEntry, p.input, address frame 16, address frame 48,
    address p.signature scalarOffset, frame, continuation, p.count, start, 8, 32, p.bytes⟩

theorem integerGeometry {os : OS} {p : Public} {e : Extents} {ret : Address}
    {start slot resume : Nat} (g : Geometry os.profile 212 256 p e)
    (stackAligned : p.sp.toNat % 16 = 0) (enough : 64 ≤ p.signatureCapacity)
    (offset : slot = 0 ∨ slot = 32)
    (returnOffset : resume = 120 ∨ resume = 156) (returned : ret = address p.entry resume) :
    Quic.DerIntGet.Geometry os.profile 256 (integerPublic p ret start slot) ⟨e.input, 8, 32⟩ := by
  have stackSize : os.profile.stack = 0 := by cases os <;> rfl
  have returnWidth : Quic.DerIntGet.returnWidth os.profile = 4 := by cases os <;> rfl
  let f : Address := p.sp - 80
  let next := region (address f 48) 8
  let bounds := region (address f 16) 32
  let mag := region (address p.signature slot) 32
  let code := region p.entry 212
  let integer := region p.integerEntry 256
  let src := region p.input e.input
  let output := region p.signature e.signature
  let stack := region f 80
  have stackEq : p.stack os.profile = stack := by simp [Public.stack, stackSize, stack, f]
  have stackValid : stack.Valid := stackEq ▸ g.valid _ (by simp)
  have outputValid : output.Valid := g.valid _ (by simp [output])
  have wrapperValid : code.Valid := g.valid _ (by simp [code])
  have slotFits : slot + 32 ≤ e.signature := by
    have cap := g.declared.2.2
    rcases offset with rfl | rfl <;> omega
  have retFits : resume + 4 ≤ 212 := by rcases returnOffset with rfl | rfl <;> decide
  have nextIn : ∀ a, next.Contains a → stack.Contains a :=
    fun _ => containedAt stackValid (by decide) (by decide)
  have boundsIn : ∀ a, bounds.Contains a → stack.Contains a :=
    fun _ => containedAt stackValid (by decide) (by decide)
  have magIn : ∀ a, mag.Contains a → output.Contains a :=
    fun _ => containedAt outputValid slotFits (by decide)
  have retIn : ∀ a, (region ret 4).Contains a → code.Contains a := by
    rw [returned]
    exact fun _ => containedAt wrapperValid retFits (by decide)
  have stackOutput : stack.Disjoint output := by
    intro a hstack hout
    exact g.writableDisjoint.2.2 a hout (stackEq.symm ▸ hstack)
  have stackApart {b : Region} (hb : b ∈ [src, p.boundsRegion, code, integer,
      region p.continuation (Quic.DerIntGet.returnWidth os.profile)]) : stack.Disjoint b := by
    rw [← stackEq]
    exact g.exclusive _ (by simp) _ hb
  have sigApart {b : Region} (hb : b ∈ [src, p.boundsRegion, code, integer,
      region p.continuation (Quic.DerIntGet.returnWidth os.profile)]) : output.Disjoint b :=
    g.exclusive _ (by simp [output]) _ hb
  have inputAligned := g.aligned p.input (by simp)
  have magAligned := g.aligned p.signature (by simp)
  have baseAligned : f.toNat % 8 = 0 := by
    have h := frameBaseAligned stackAligned
    change f.toNat % 16 = 0 at h
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), h]
  have inValid : src.Valid := g.valid _ (by simp [src])
  have leafValid : integer.Valid := g.valid _ (by simp [integer])
  have nextValid : next.Valid := validAt stackValid (by decide) (by decide)
  have magValid : mag.Valid := validAt outputValid slotFits (by decide)
  have boundsValid : bounds.Valid := validAt stackValid (by decide) (by decide)
  refine ⟨g.declared.1, Nat.le_refl 8, Nat.le_refl 32, g.captured, inValid,
    nextValid, magValid, boundsValid, ?_, leafValid, ?_, ?_, ?_, ?_, ?_⟩
  · change (region f os.profile.stack).Valid
    rw [stackSize]
    change f.toNat + 0 ≤ 2^64
    exact Nat.le_of_lt (BitVec.isLt f)
  · rw [returnWidth, returned]
    exact validAt wrapperValid retFits (by decide)
  · intro a ha
    change a ∈ [p.input,address f 16,address f 48,address p.signature slot] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact inputAligned
    · exact alignedAt baseAligned (by decide)
    · exact alignedAt baseAligned (by decide)
    · apply alignedAt magAligned
      rcases offset with rfl | rfl <;> decide
  · intro r hr b hb a ha hb'
    change r ∈ [next, mag] at hr
    change b ∈ [src,bounds,region f os.profile.stack,integer,
      region ret (Quic.DerIntGet.returnWidth os.profile)] at hb
    rw [stackSize, returnWidth] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr hb
    rcases hr with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact stackApart (by simp) a (nextIn a ha) hb'
    · have x := (add_toNat f stackValid (by decide : 48 < 80))
      have y := (add_toNat f stackValid (by decide : 16 < 80))
      change (address f 48).toNat ≤ a.toNat ∧ a.toNat < (address f 48).toNat + 8 at ha
      change (address f 16).toNat ≤ a.toNat ∧ a.toNat < (address f 16).toNat + 32 at hb'
      omega
    · exact Nat.not_lt_of_ge hb'.1 hb'.2
    · exact stackApart (by simp) a (nextIn a ha) hb'
    · exact stackApart (by simp) a (nextIn a ha) (retIn a hb')
    · exact sigApart (by simp) a (magIn a ha) hb'
    · exact stackOutput a (boundsIn a hb') (magIn a ha)
    · exact Nat.not_lt_of_ge hb'.1 hb'.2
    · exact sigApart (by simp) a (magIn a ha) hb'
    · exact sigApart (by simp) a (magIn a ha) (retIn a hb')
  · exact fun a hn hm => stackOutput a (nextIn a hn) (magIn a hm)
  · intro h
    apply g.separateCode ret _ h
    rw [returned]
    exact Quic.DerIntGet.contains_of_index _ wrapperValid (by omega)

end Quic.DerSigGet.ARM64

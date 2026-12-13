import Proofs.QuicRecvPNRISCV64Sites

noncomputable section
namespace Quic.RecvPN.RISCV64

open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1000000

def frameBase (g : Guest) : Address := g.stack - 128
def frameSlot (g : Guest) (off : Nat) : Address := addr (frameBase g) off

theorem frameBaseNat {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    (frameBase g).toNat = g.stack.toNat - 128 := by
  exact BitVec.toNat_sub_of_le (x := g.stack) (y := 128#64) loaded.geom.stackBase

theorem stackLocal (g : Guest) : localStack .linuxRV g.stack = ⟨frameBase g,128⟩ := rfl
theorem stackExtent (g : Guest) : stackRegion .linuxRV g.stack = ⟨frameBase g,128⟩ := rfl

theorem frameSlotFits {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (bound : off+8 ≤ 128) :
    Fits (localStack .linuxRV g.stack) (frameSlot g off) 8 := by
  rw [stackLocal]
  change (frameBase g).toNat ≤ (frameSlot g off).toNat ∧
      (frameSlot g off).toNat + 8 ≤ (frameBase g).toNat + 128
  have enough := loaded.geom.stackBase
  rw [frameSlot, addrNat _ _ (by rw [frameBaseNat loaded]; have := g.stack.isLt; omega)]
  omega

theorem frameSlotAligned {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (align : off % 8 = 0)
    (bound : off + 8 ≤ 128) : (frameSlot g off).toNat % 8 = 0 := by
  have enough := loaded.geom.stackBase
  rw [frameSlot, addrNat _ _ (by rw [frameBaseNat loaded]; have := g.stack.isLt; omega), frameBaseNat loaded]
  have geom := loaded.geom.stackAligned
  change g.stack.toNat % 16 = 0 at geom
  omega

theorem frameRead {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (align : off % 8 = 0)
    (bound : off+8 ≤ 128) : MayRead g (frameSlot g off) :=
  ⟨frameSlotAligned loaded off align bound, Or.inr (Or.inr
    (by rw [stackExtent, ← stackLocal]; exact frameSlotFits loaded off bound))⟩

theorem frameWrite {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (align : off % 8 = 0)
    (bound : off+8 ≤ 128) : MayWrite g (frameSlot g off) :=
  ⟨frameSlotAligned loaded off align bound, Or.inr (Or.inr (frameSlotFits loaded off bound))⟩

theorem frameSlotNoWrap {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (bound : off+8 ≤ 128) :
    (frameSlot g off).toNat + 8 ≤ 2^64 := by
  have fits := (frameSlotFits loaded off bound).2
  rw [stackLocal] at fits
  have enough := loaded.geom.stackBase
  have base := frameBaseNat loaded
  have lim := g.stack.isLt
  change (frameSlot g off).toNat + 8 ≤ (frameBase g).toNat + 128 at fits
  omega

theorem spaceSizeBound {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    g.layout.space.base.toNat + spaceSize ≤ 2^64 := by
  have valid := loaded.geom.valid g.layout.space (by simp)
  unfold Region.Valid at valid
  exact Nat.le_trans (Nat.add_le_add_left loaded.geom.extent.1 _) valid

theorem spaceWord {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (align : off % 8 = 0)
    (bound : off+8 ≤ spaceSize) :
    (addr g.layout.space.base off).toNat % 8 = 0 ∧ Fits g.layout.spaceRegion (addr g.layout.space.base off) 8 := by
  have valid := spaceSizeBound loaded
  have address := addrNat g.layout.space.base off (by omega)
  have base := loaded.geom.aligned.1
  change (_ % 8 = 0) ∧ g.layout.space.base.toNat ≤ _ ∧ _ + 8 ≤ g.layout.space.base.toNat + spaceSize
  rw [address]
  omega

theorem spaceRead {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (align : off % 8 = 0)
    (bound : off+8 ≤ spaceSize) : MayRead g (addr g.layout.space.base off) :=
  ⟨(spaceWord loaded off align bound).1, Or.inl (spaceWord loaded off align bound).2⟩

theorem spaceWrite {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat) (align : off % 8 = 0)
    (bound : off+8 ≤ spaceSize) : MayWrite g (addr g.layout.space.base off) :=
  ⟨(spaceWord loaded off align bound).1, Or.inl (spaceWord loaded off align bound).2⟩

theorem packetRead {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) : MayRead g g.layout.packet.base :=
  ⟨loaded.geom.aligned.2.1, Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)⟩

theorem seenWrite {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) : MayWrite g g.layout.seen.base :=
  ⟨loaded.geom.aligned.2.2, Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩)⟩

theorem frameAddressNat {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (off : Nat)
    (within : off < 128) : (frameSlot g off).toNat = (frameBase g).toNat + off := by
  unfold frameSlot
  apply addrNat
  have enough := loaded.geom.stackBase
  rw [frameBaseNat loaded]
  have lim := g.stack.isLt
  omega

theorem frameSlotsApart {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (a b : Nat)
    (bitsA : a+8 ≤ 128) (bitsB : b+8 ≤ 128) (sep : a+8 ≤ b ∨ b+8 ≤ a) :
    ∀ i < 8, ∀ j < 8, addr (frameSlot g a) i ≠ addr (frameSlot g b) j := by
  intro i hi j hj eq
  have same := congrArg BitVec.toNat eq
  change (addr (addr (frameBase g) a) i).toNat = (addr (addr (frameBase g) b) j).toNat at same
  rw [addrPlus, addrPlus, ← show frameSlot g (a + i) = addr (frameBase g) (a + i) from rfl,
    ← show frameSlot g (b + j) = addr (frameBase g) (b + j) from rfl,
    frameAddressNat loaded _ (by omega), frameAddressNat loaded _ (by omega)] at same
  omega

theorem frameSlotMember {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (a : Nat)
    (bound : a+8 ≤ 128) (j : Nat) (lane : j < 8) :
    (localStack .linuxRV g.stack).Contains (addr (frameSlot g a) j) := by
  rw [stackLocal]
  change (frameBase g).toNat ≤ (addr (addr (frameBase g) a) j).toNat ∧
    (addr (addr (frameBase g) a) j).toNat < (frameBase g).toNat + 128
  rw [addrPlus, ← show frameSlot g (a + j) = addr (frameBase g) (a + j) from rfl,
    frameAddressNat loaded _ (by omega)]
  omega

theorem packetNoWrap {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    g.layout.packet.base.toNat + 8 ≤ 2^64 := by
  have packet := loaded.geom.valid g.layout.packet (by simp)
  exact Nat.le_trans (Nat.add_le_add_left loaded.geom.extent.2.1 _) packet

theorem seenNoWrap {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    g.layout.seen.base.toNat + 8 ≤ 2^64 := by
  have seen := loaded.geom.valid g.layout.seen (by simp)
  exact Nat.le_trans (Nat.add_le_add_left loaded.geom.extent.2.2 _) seen

theorem countNoWrap {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    (addr g.layout.space.base 72).toNat + 8 ≤ 2^64 := by
  have lim := spaceSizeBound loaded
  change g.layout.space.base.toNat+496 ≤ 2^64 at lim
  rw [addrNat _ _ (by omega)]
  omega

theorem fitMember {r : Region} {a : Address} {n : Nat}
    (valid : r.Valid) (fit : Fits r a n) (i : Nat) (lane : i < n) : r.Contains (addr a i) := by
  unfold Region.Valid at valid
  unfold Fits at fit
  obtain ⟨low, high⟩ := fit
  unfold Region.Contains
  rw [addrNat _ _ (by omega)]
  omega

theorem stackDisjoint {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (r : Region) (data : r ∈ [g.layout.space,g.layout.packet,g.layout.seen]) :
    r.Disjoint (localStack .linuxRV g.stack) := by
  have all := loaded.geom.separate
  simp only [List.mem_cons, List.not_mem_nil, or_false] at data
  have eq : localStack .linuxRV g.stack = stackRegion .linuxRV g.stack := rfl
  rw [eq]
  rcases data with rfl | rfl | rfl
  · exact (List.pairwise_cons.mp all).1 _ (by simp)
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp all).2).1 _ (by simp)
  · exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp all).2).2).1 _ (by simp)

theorem packetFits {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    Fits g.layout.packet g.layout.packet.base 8 :=
  ⟨Nat.le_refl _, Nat.add_le_add_left loaded.geom.extent.2.1 _⟩

theorem seenFits {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    Fits g.layout.seen g.layout.seen.base 8 :=
  ⟨Nat.le_refl _, Nat.add_le_add_left loaded.geom.extent.2.2 _⟩

theorem widenSpaceFits {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {a : Address} {n : Nat}
    (small : Fits g.layout.spaceRegion a n) : Fits g.layout.space a n :=
  ⟨small.1,Nat.le_trans small.2 (Nat.add_le_add_left loaded.geom.extent.1 _)⟩

theorem outsideDataWord {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {a : Address}
    {r : Region} (fit : Fits r a 8) (data : r ∈ [g.layout.space,g.layout.packet,g.layout.seen]) :
    ∀ i < 8, ¬ (localStack .linuxRV g.stack).Contains (addr a i) := by
  intro i lane
  have valid := loaded.geom.valid r (by simpa using (List.mem_append_left
    ([stackRegion .linuxRV g.stack,callerRegion l] ++ codeRegions l) data))
  exact stackDisjoint loaded r data _ (fitMember valid fit i lane)

theorem frameDataApart {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {r : Region} {data : Address} (fit : Fits r data 8)
    (dataRegion : r ∈ [g.layout.space,g.layout.packet,g.layout.seen])
    (off : Nat) (bound : off + 8 ≤ 128) :
    ∀ i < 8, ∀ j < 8, addr (frameSlot g off) i ≠ addr data j := by
  intro i hi j hj eq
  exact outsideDataWord loaded fit dataRegion j hj (eq ▸ frameSlotMember loaded off bound i hi)

end Quic.RecvPN.RISCV64

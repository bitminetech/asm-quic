import Proofs.QuicRecvPNARM64Nested

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000

theorem spaceValid {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) : b.spaceRegion.Valid := by
  have valid := g.valid b.space (by simp)
  have extent := g.extent.1
  change b.space.base.toNat + spaceSize ≤ 2^64
  unfold Region.Valid at valid
  omega

theorem helperWriteFits {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {p : Address} (write : HelperWrites b.space.base p) :
    Fits b.spaceRegion p 8 := by
  have valid := spaceValid g
  rcases write with h | ⟨i, small, half, hf, h⟩
  · rw [h]
    exact fitsAt valid (by decide) (show 72 + 8 ≤ spaceSize by decide)
  · rw [h]
    rcases hf with rfl | rfl
    · have addrEq : Quic.RangeInsert.ARM64.rangeAddr b.space.base i + 0 =
          addr b.space.base (80 + 16 * i) := by
        unfold Quic.RangeInsert.ARM64.rangeAddr addr
        rw [BitVec.ofNat_add]
        simp [BitVec.add_assoc]
      rw [addrEq]
      exact fitsAt valid (by decide) (show 80 + 16*i + 8 ≤ spaceSize by unfold spaceSize; omega)
    · have addrEq : Quic.RangeInsert.ARM64.rangeAddr b.space.base i + 8 =
          addr b.space.base (80 + 16 * i + 8) := by
        unfold Quic.RangeInsert.ARM64.rangeAddr addr
        rw [BitVec.ofNat_add, BitVec.ofNat_add]
        simp [BitVec.add_assoc]
      rw [addrEq]
      exact fitsAt valid (by decide) (show 80 + 16*i + 8 + 8 ≤ spaceSize by unfold spaceSize; omega)

theorem helperWriteDisjoint {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (g : Geometry l b sp) {p : Address} (write : HelperWrites b.space.base p)
    {r : Region} (member : r ∈ codeRegions l) :
    ∀ i < 8, ∀ j < r.size, addr p i ≠ addr r.base j := by
  have fits := helperWriteFits g write
  intro i hi j hj same
  have v := spaceValid g
  have ext := g.extent.1
  change b.space.base.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ b.space.base.toNat + spaceSize at fits
  change b.space.base.toNat + spaceSize ≤ 2^64 at v
  have wrap : (⟨p, 8⟩ : Region).Valid := by
    change p.toNat + 8 ≤ 2^64
    omega
  have footprint := addrNat (r := ⟨p, 8⟩) wrap hi
  have pIn : b.space.Contains (addr p i) := by
    unfold Region.Contains
    change (addr p i).toNat = p.toNat + i at footprint
    rw [footprint]
    omega
  apply spaceDisjointCode g member _ pIn
  exact same.symm ▸ regionAt (codeValid g r member) hj

structure LeafArguments (b : Layout) (s : State) : Prop where
  space : s.readReg64 .x0 = b.space.base
  readable : ∀ a, Fits b.spaceRegion a 8 → s.mem.canRead a 8 = true
  writable : ∀ a, Fits b.spaceRegion a 8 → s.mem.canWrite a 8 = true
  iReadable : s.mem.canRead (s.readReg64 .x1) 8 = true

theorem insertBoundEntry {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    {s : State} (g : Geometry l b sp) (args : LeafArguments b s)
    (image : HasImage (Linked.insertEntry l) (Linked.insertCode os.profile) s.mem)
    (status : s.status = .Running) (pc : s.pc = Linked.insertEntry l)
    (pnReadable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    Quic.RangeInsert.ARM64.CallEntry (Linked.insertEntry l) s := by
  let r : Region := ⟨Linked.insertEntry l, (Linked.insertCode os.profile).bytes.length⟩
  have member : r ∈ codeRegions l := by simp [r, codeRegions]
  have size : r.size = 128 := by cases os <;> rfl
  have apart (p : Address) (within : HelperWrites b.space.base p) :
      Quic.RangeInsert.ARM64.Apart (Linked.insertEntry l) p := by
    intro i hi j hj
    exact helperWriteDisjoint g within member i hi j (size.symm ▸ hj)
  have space : Quic.RangeInsert.ARM64.w s 0 = b.space.base := args.space
  have count : HelperWrites b.space.base (b.space.base + 72) := Or.inl rfl
  refine ⟨bindInsertText image, status, pc, ?_, args.iReadable, pnReadable, ?_, ?_, ?_⟩
  · rw [space]
    exact args.readable _ (helperWriteFits g count)
  · rw [space]
    exact args.writable _ (helperWriteFits g count)
  · rw [space]
    exact apart _ count
  · intro index bound half h
    rw [space]
    let a := Quic.RangeInsert.ARM64.rangeAddr b.space.base index + half
    have within : HelperWrites b.space.base a := Or.inr ⟨index, bound, half, h, rfl⟩
    exact ⟨args.readable _ (helperWriteFits g within), args.writable _ (helperWriteFits g within),
      apart _ within⟩

theorem removeBoundEntry {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    {s : State} (g : Geometry l b sp) (args : LeafArguments b s)
    (image : HasImage (Linked.removeEntry l) (Linked.removeCode os.profile) s.mem)
    (status : s.status = .Running) (pc : s.pc = Linked.removeEntry l) :
    Quic.RangeRemove.ARM64.CallEntry (Linked.removeEntry l) s := by
  let r : Region := ⟨Linked.removeEntry l, (Linked.removeCode os.profile).bytes.length⟩
  have member : r ∈ codeRegions l := by simp [r, codeRegions]
  have size : r.size = 92 := by cases os <;> rfl
  have apart (p : Address) (within : HelperWrites b.space.base p) :
      Quic.RangeRemove.ARM64.Apart (Linked.removeEntry l) p := by
    intro i hi j hj
    exact helperWriteDisjoint g within member i hi j (size.symm ▸ hj)
  have space : s.readReg64 (.gpr 0) = b.space.base := args.space
  have count : HelperWrites b.space.base (b.space.base + 72) := Or.inl rfl
  refine ⟨bindRemoveText image, status, pc, ?_, args.iReadable, ?_, ?_, ?_⟩
  · rw [space]
    exact args.readable _ (helperWriteFits g count)
  · rw [space]
    exact args.writable _ (helperWriteFits g count)
  · rw [space]
    exact apart _ count
  · intro index bound half h
    rw [space]
    let a := Quic.RangeRemove.ARM64.rangeAddr b.space.base index + half
    have within : HelperWrites b.space.base a := Or.inr ⟨index, bound, half, h, rfl⟩
    exact ⟨args.readable _ (helperWriteFits g within), args.writable _ (helperWriteFits g within),
      apart _ within⟩

end Quic.RecvPN.ARM64

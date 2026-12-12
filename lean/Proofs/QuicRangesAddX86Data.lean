import Proofs.QuicRangesAddX86PublicBytes
import Proofs.QuicRangesAddX86Fetch
import Proofs.QuicRangesAddDeterministic

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Event Load)
open Quic.CrxTouches.Registered (Chain Obs Fits)

attribute [local irreducible] memoryBytes listBytes

/-- Each read may observe only bytes fixed by the original public inputs. -/
def DataAccess (os : OS) (l : Layout) (mem : ByteMemory) (e : Event) : Prop :=
  safe os.profile image mem l e ∧
    (e.kind = .read → ∀ i < e.width, PublicByte mem l (e.address + BitVec.ofNat 64 i))

private theorem in_region {region : Region} (valid : region.Valid) (offset width : Nat)
    (positive : 0 < width) (within : offset + width ≤ region.size) :
    Fits region ⟨.read, region.base + BitVec.ofNat 64 offset, width⟩ := by
  have extent : region.base.toNat + region.size ≤ 2^64 := valid
  have small : offset < 2^64 := by omega
  have addr : region.base.toNat + offset < 2^64 := by omega
  change region.base.toNat ≤ (region.base + BitVec.ofNat 64 offset).toNat ∧
    (region.base + BitVec.ofNat 64 offset).toNat + width ≤ region.base.toNat + region.size
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt addr]
  omega

private theorem interior_address {region : Region} (valid : region.Valid) (offset : Nat)
    (within : offset < region.size) :
    (region.base + BitVec.ofNat 64 offset).toNat = region.base.toNat + offset := by
  have extent : region.base.toNat + region.size ≤ 2^64 := valid
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2^64),
    Nat.mod_eq_of_lt (by omega : region.base.toNat + offset < 2^64)]

theorem read_request (os : OS) (l : Layout) (mem : ByteMemory) (offset : Nat)
    (valid : (requestLoan l).Valid) (within : offset + 8 ≤ 24) :
    DataAccess os l mem ⟨.read, l.request + BitVec.ofNat 64 offset, 8⟩ := by
  refine ⟨⟨by change 0 < 8; decide, .inr (.inl (in_region valid offset 8 (by decide) within))⟩, ?_⟩
  intro _ i hi
  change i < 8 at hi
  apply Or.inr
  apply Or.inr
  apply Or.inl
  change l.request.toNat ≤ (l.request + BitVec.ofNat 64 offset + BitVec.ofNat 64 i).toNat ∧
    (l.request + BitVec.ofNat 64 offset + BitVec.ofNat 64 i).toNat < l.request.toNat + 24
  have addr := interior_address valid (offset+i) (by change offset + i < 24; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    show (l.request + BitVec.ofNat 64 (offset+i)).toNat = l.request.toNat + (offset+i) from addr]
  omega

theorem read_header (os : OS) (l : Layout) (mem : ByteMemory)
    (valid : (listLoan mem l).Valid) :
    DataAccess os l mem ⟨.read, l.list, 1⟩ := by
  have width : 1 ≤ listBytes mem l := by
    unfold listBytes
    dsimp only
    split <;> simp [RangesRemove.listSize] <;> omega
  have range := in_region valid 0 1 (by decide) (by exact width)
  refine ⟨⟨by change 0 < 1; decide, .inl ?_⟩, ?_⟩
  · simpa using range
  · intro _ i hi
    change i < 1 at hi
    have zero : i = 0 := by omega
    subst i
    exact .inl (BitVec.add_zero _)

theorem read_stack (os : OS) (l : Layout) (mem : ByteMemory)
    (valid : (stackLoan l os.profile).Valid) :
    DataAccess os l mem ⟨.read, l.stack, 8⟩ := by
  have size : os.profile.stack = 8 := by cases os <;> rfl
  have bounds : 0 + 8 ≤ (stackLoan l os.profile).size := by
    change 8 ≤ os.profile.stack
    simp [size]
  have range := in_region valid 0 8 (by decide) bounds
  refine ⟨⟨by change 0 < 8; decide, .inr (.inr ⟨size, by simpa using range⟩)⟩, ?_⟩
  intro _ i hi
  change i < 8 at hi
  right
  right
  right
  right
  change l.stack.toNat ≤ (l.stack + BitVec.ofNat 64 i).toNat ∧
    (l.stack + BitVec.ofNat 64 i).toNat < l.stack.toNat + 8
  have addr := interior_address valid i (by change i < os.profile.stack; rwa [size])
  rw [show (l.stack + BitVec.ofNat 64 i).toNat = l.stack.toNat+i from addr]
  omega

theorem read_slot (os : OS) (l : Layout) (mem : ByteMemory) (slot part : Nat)
    (supported : RangesRemove.supportedCapacity (requestAt mem l.request.toNat).capacity)
    (fitting : RangesRemove.count mem l.list.toNat ≤ (requestAt mem l.request.toNat).capacity)
    (valid : (listLoan mem l).Valid) (active : slot < RangesRemove.count mem l.list.toNat)
    (inside : part ≤ 8) :
    DataAccess os l mem ⟨.read, l.list + BitVec.ofNat 64 (8 + 16*slot + part), 8⟩ := by
  let off := 8 + 16*slot + part
  have width : listBytes mem l = RangesRemove.listSize (requestAt mem l.request.toNat).capacity := by
    unfold listBytes
    exact if_pos supported
  have covers : off + 8 ≤ (listLoan mem l).size := by
    change off + 8 ≤ listBytes mem l
    rw [width]
    unfold RangesRemove.listSize
    dsimp [off]
    omega
  refine ⟨⟨by change 0 < 8; decide, .inl (in_region valid off 8 (by decide) covers)⟩, ?_⟩
  intro _ i hi
  change i < 8 at hi
  apply Or.inr
  apply Or.inl
  refine ⟨supported, fitting, ?_⟩
  change l.list.toNat + 8 ≤ (l.list + BitVec.ofNat 64 off + BitVec.ofNat 64 i).toNat ∧
    (l.list + BitVec.ofNat 64 off + BitVec.ofNat 64 i).toNat <
      l.list.toNat + RangesRemove.listSize (RangesRemove.count mem l.list.toNat)
  have addr := interior_address valid (off+i) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add,
    show (l.list + BitVec.ofNat 64 (off+i)).toNat = l.list.toNat+off+i by simpa [Nat.add_assoc] using addr]
  unfold RangesRemove.listSize
  dsimp [off]
  omega

theorem write_list (os : OS) (l : Layout) (mem : ByteMemory) (offset width : Nat)
    (valid : (listLoan mem l).Valid) (positive : 0 < width) (covers : offset + width ≤ listBytes mem l) :
    DataAccess os l mem ⟨.write, l.list + BitVec.ofNat 64 offset, width⟩ := by
  refine ⟨⟨positive, ?_⟩, by simp⟩
  exact in_region valid offset width positive covers

def DataTransition (os : OS) (l : Layout) (mem : ByteMemory) (s : Cpu) (o : Obs) (t : Cpu) : Prop :=
  transition l.code l.continuation s o t ∧ ∀ e ∈ o.data, DataAccess os l mem e

theorem data_transitions {os : OS} {l : Layout} {mem : ByteMemory} {s t : Cpu} {obs : List Obs}
    (chain : Chain (DataTransition os l mem) s obs t) :
    Chain (transition l.code l.continuation) s obs t := by
  induction chain with
  | nil => exact .nil _
  | next edge _ ih => exact .next edge.1 ih

theorem checked_data {os : OS} {l : Layout} {mem : ByteMemory} {s t : Cpu} {obs : List Obs}
    (chain : Chain (DataTransition os l mem) s obs t) :
    ∀ o ∈ obs, ∀ e ∈ o.data, DataAccess os l mem e := by
  induction chain with
  | nil => simp
  | next edge _ ih =>
    intro o h
    rcases List.mem_cons.mp h with rfl | h
    · exact edge.2
    · exact ih o h

end Quic.RangesAdd.X86_64

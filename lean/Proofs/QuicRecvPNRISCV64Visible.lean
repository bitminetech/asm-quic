import Proofs.QuicRecvPNRISCV64LeafImage

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 400000

def OutsideAgree (g : Guest) (a b : ByteMemory) : Prop :=
  ∀ q < 2^64, ¬ (localStack .linuxRV g.stack).Contains (BitVec.ofNat 64 q) → a q = b q

theorem BytesAgree.outside {g : Guest} {a b : ByteMemory} (h : BytesAgree a b) : OutsideAgree g a b :=
  fun q valid _ => h q valid

theorem OutsideAgree.trans {g : Guest} {a b c : ByteMemory} (h : OutsideAgree g a b)
    (k : OutsideAgree g b c) : OutsideAgree g a c :=
  fun q valid outside => (h q valid outside).trans (k q valid outside)

theorem OutsideAgree.store {g : Guest} {a b : ByteMemory} (h : OutsideAgree g a b) (p v : Nat) :
    OutsideAgree g (wordStore a p v) (wordStore b p v) := by
  intro q valid outside
  unfold wordStore
  split
  · rfl
  · exact h q valid outside

theorem visibleFrame {g : Guest} {s : RAMMachine} (h : outsideFrame g s) :
    OutsideAgree g (bytesAt g s) (entryBytes g) := by
  intro q _ outside
  unfold bytesAt entryBytes
  rw [h _ outside]

theorem spaceVisible {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (q : Nat)
    (lower : g.layout.space.base.toNat ≤ q) (upper : q < g.layout.space.base.toNat + 496) :
    q < 2^64 ∧ ¬ (localStack .linuxRV g.stack).Contains (BitVec.ofNat 64 q) := by
  have valid := spaceSizeBound loaded
  change g.layout.space.base.toNat + 496 ≤ 2^64 at valid
  have bounded : q < 2^64 := by omega
  refine ⟨bounded, stackDisjoint loaded g.layout.space (by simp) _ ?_⟩
  change g.layout.space.base.toNat ≤ (BitVec.ofNat 64 q).toNat ∧
    (BitVec.ofNat 64 q).toNat < g.layout.space.base.toNat + g.layout.space.size
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  have extent := loaded.geom.extent.1
  change 496 ≤ g.layout.space.size at extent
  omega

theorem OutsideAgree.remove {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {a b : ByteMemory} (same : OutsideAgree g a b) (count i fuel : Nat) (bound : i + fuel < 12) :
    OutsideAgree g (removalTailImage g.layout.space.base.toNat count i fuel a)
      (removalTailImage g.layout.space.base.toNat count i fuel b) := by
  intro q valid outside
  rw [removalTailAt, removalTailAt]
  split
  · rfl
  split
  · rename_i reads
    have h := spaceVisible loaded (q + 16) (by unfold slotAddress rangesOffset at reads; omega)
      (by unfold slotAddress rangesOffset at reads; omega)
    exact same _ h.1 h.2
  · exact same _ valid outside

theorem OutsideAgree.insert {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {a b : ByteMemory} (same : OutsideAgree g a b) (i : Nat) (allowed : i ≤ insertCursor g ∨ i = 12) :
    OutsideAgree g (insertRunImage g i a) (insertRunImage g i b) := by
  by_cases full : i = 12
  · simpa only [insertRunImage, if_pos full] using same
  have sized : i + (insertCursor g - i) = insertCursor g := by omega
  have bound : insertCursor g < 12 := by unfold insertCursor; omega
  intro q valid outside
  simp only [insertRunImage, if_neg full]
  rw [insertionTailAt a _ _ _ _ _ _ _ sized, insertionTailAt b _ _ _ _ _ _ _ sized]
  split
  · rfl
  split
  · rfl
  split
  · rename_i reads
    have h := spaceVisible loaded (q - 16) (by unfold slotAddress rangesOffset at reads; omega)
      (by unfold slotAddress rangesOffset at reads; omega)
    exact same _ h.1 h.2
  · exact same _ valid outside

end Quic.RecvPN.RISCV64

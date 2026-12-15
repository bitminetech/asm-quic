import Proofs.QuicDropSpaceRecordsGeometry
import Proofs.QuicRingTidyByteBridge

namespace Quic.DropSpaceRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Registered
open Quic.Baseline (Address Region)
open Quic.RingTidy (machineWord machineStore MachineBytes)

variable {f : MachineBytes} {r : Region} {d : Bytes} {i : Nat}

theorem Mirrors.read (h : Mirrors f r d) (v : r.Valid) (room : i+8 ≤ r.size) :
    machineWord f (offset r.base i) = w (readWord d i) := by
  let g : MachineBytes := fun p => f (r.base + p)
  have eq : readWord (view f r) i = readWord d i := by
    rw [readExpanded,readExpanded]
    unfold Mirrors at h
    simp (disch := omega) only [h]
  rw [← eq]
  have direct : machineWord f (offset r.base i) = machineWord g (w i) := by
    simp only [machineWord,g,offset,w,BitVec.add_assoc]
  rw [direct]
  apply BitVec.eq_of_toNat_eq
  rw [wn (readBound _ _)]
  exact RingTidy.projected_word g i (by unfold Region.Valid at v;omega)

theorem Mirrors.store (h : Mirrors f r d) (valid : r.Valid) (room : i+8 ≤ r.size)
    (x : Nat) (small : x < 2^64) :
    Mirrors (machineStore f (offset r.base i) (w x)) r (writeWord d i x) := by
  let g : MachineBytes := fun p => f (r.base + p)
  intro j hj
  have inside : j < 2^64 := by unfold Region.Valid at valid;omega
  have fit : i+8 ≤ 2^64 := by unfold Region.Valid at valid;omega
  have pr := RingTidy.projected_store g i (w x) fit j inside
  rw [wn small] at pr
  have sub : offset r.base j - offset r.base i = w j - w i := by
    unfold offset w;bv_omega
  change UInt8.ofBitVec (machineStore f (offset r.base i) (w x) (offset r.base j)) = _
  unfold machineStore
  rw [sub]
  refine pr.trans ?_
  change writeWord (view f r) i x j = _
  unfold writeWord
  split
  · rfl
  · exact h j hj

theorem Mirrors.other (h : Mirrors f r d) (v : r.Valid) {y : Address} (x : Address)
    (out : ∀ j < 8, ¬r.Contains (offset y j)) : Mirrors (machineStore f y x) r d := by
  intro j hj
  have ne : ¬ (offset r.base j - y).toNat < 8 := by
    intro lt
    apply out _ lt
    have back : offset y (offset r.base j - y).toNat = offset r.base j := by
      unfold offset; simp only [BitVec.ofNat_toNat];bv_omega
    rw [back]
    exact Fits.atByte (x := r.base) (n := r.size) ⟨Nat.le_refl _,Nat.le_refl _⟩ v j hj
  simp only [view,machineStore,if_neg ne]
  exact h j hj

end Registered

end Quic.DropSpaceRecords

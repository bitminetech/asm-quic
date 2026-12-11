import Proofs.QuicCidPutRISCV64Control

noncomputable section
set_option maxHeartbeats 1600000
namespace Quic.CidPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Copy (address Inside)
open Quic.Put24.Contract (Load)

theorem patchRegs (s : RAMMachine) (physical word : Address) :
    (patchWord s physical word).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih => exact ih _

theorem physicalAdd {l : Load .linuxRV} {s : Input} (h : Entry l s) (i j : Nat)
    (bound : i + j < 32) :
    address (s.physicalAt (address s.dst i)) j = s.physicalAt (address s.dst (i + j)) := by
  rw [h.placement i (by omega), h.placement _ bound, addressOf]

theorem stablePatchWord {l : Load .linuxRV} {s : Input} (h : Entry l s) {now : RAMMachine}
    (stable : Stable s now) (i : Nat) (hi : i + 8 ≤ 32) (value : Address) :
    Stable s (patchWord now (s.physicalAt (address s.dst i)) value) := by
  refine ⟨?_, ?_⟩
  · simpa only [RegistersPreserved, patchRegs] using stable.1
  · intro index apart
    rw [patchWord_outside]
    · exact stable.2 index apart
    · intro j hj
      have same : s.physicalAt (address s.dst i) + BitVec.ofNat 64 j =
          s.physicalAt (address s.dst (i+j)) := physicalAdd h i j (by omega)
      rw [same]
      exact apart _ (by omega)

theorem stablePatchByte {s : Input} {now : RAMMachine} (stable : Stable s now)
    (i : Nat) (hi : i < 32) (value : BitVec 8) :
    Stable s (patchRAM now (s.physicalAt (address s.dst i)) value) := by
  refine ⟨stable.1, ?_⟩
  intro index apart
  change s.state.mem[index]? = (now.mem.insert (s.physicalAt (address s.dst i)).toNat value)[index]?
  simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, if_neg (Ne.symm (apart i hi))]
  exact stable.2 index apart

theorem apartPhysical {l : Load .linuxRV} {s : Input} (h : Entry l s) (i : Nat) (hi : i < 32)
    (a : Address) (apart : a ≠ address s.dst i) :
    (s.physicalAt a).toNat ≠ (s.physicalAt (address s.dst i)).toNat := by
  by_cases inside : Inside s.dst 32 a
  · let j := a.toNat - s.dst.toNat
    have ja : address s.dst j = a := Quic.Copy.address_index _ _ inside.1
    have hj : j < 32 := by have := inside.2; dsimp [j]; omega
    have ij : j ≠ i := by intro eq; exact apart (eq ▸ ja).symm
    rw [← ja, h.placement j hj, h.placement i hi]
    have n₁ : (address (s.physicalAt s.dst) j).toNat = (s.physicalAt s.dst).toNat + j :=
      Quic.Copy.address_toNat _ _ (by have := h.placementValid; omega)
    have n₂ : (address (s.physicalAt s.dst) i).toNat = (s.physicalAt s.dst).toNat + i :=
      Quic.Copy.address_toNat _ _ (by have := h.placementValid; omega)
    omega
  · exact h.noAlias a inside i hi

theorem wordViewAt {l : Load .linuxRV} {s : Input} (h : Entry l s) (now : RAMMachine)
    (i j : Nat) (hj : j < 8) (bound : i + j < 32) (value : Address) :
    view (patchWord now (s.physicalAt (address s.dst i)) value) s.physicalAt (address s.dst (i + j)) =
      (value >>> (8 * j)).setWidth 8 := by
  unfold view
  rw [← physicalAdd h i j bound]
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (patchWord_byte now _ _ j hj)

theorem wordViewFrame {l : Load .linuxRV} {s : Input} (h : Entry l s) (now : RAMMachine)
    (i : Nat) (hi : i + 8 ≤ 32) (value a : Address)
    (apart : ∀ j, j < 8 → a ≠ address s.dst (i + j)) :
    view (patchWord now (s.physicalAt (address s.dst i)) value) s.physicalAt a =
      view now s.physicalAt a := by
  unfold view
  rw [patchWord_outside]
  intro j hj
  change (s.physicalAt a).toNat ≠ (address (s.physicalAt (address s.dst i)) j).toNat
  rw [physicalAdd h i j (by omega)]
  exact apartPhysical h _ (by omega) a (apart j hj)

theorem byteViewAt (s : Input) (now : RAMMachine) (i : Nat) (value : BitVec 8) :
    view (patchRAM now (s.physicalAt (address s.dst i)) value) s.physicalAt (address s.dst i) = value := by
  simp [view, patchRAM]

theorem byteViewFrame {l : Load .linuxRV} {s : Input} (h : Entry l s) (now : RAMMachine)
    (i : Nat) (hi : i < 32) (value : BitVec 8) (a : Address)
    (apart : a ≠ address s.dst i) :
    view (patchRAM now (s.physicalAt (address s.dst i)) value) s.physicalAt a = view now s.physicalAt a := by
  have apart' := apartPhysical h i hi a apart
  simp [view, patchRAM, Std.ExtHashMap.getElem?_insert, Ne.symm apart']

end Quic.CidPut.RISCV64

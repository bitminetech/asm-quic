import Proofs.QuicRxLimitsRISCV64Walk

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def Guest.write64 (s : Guest) (a v : Address) : Guest :=
  { s with machine := patchWord s.machine (s.physicalAt a) v }

abbrev Guest.read8 := byte
abbrev Guest.read64 := word

structure WriteLayout (b : Buffers) (physicalAt : Address → Address) : Prop where
  bytes : ∀ a ∈ writeAddresses b, ∀ i < 8,
    physicalAt (address a i) = address (physicalAt a) i
  noAlias : ∀ a ∈ writeAddresses b, ∀ q,
    ¬ (Baseline.Region.mk a 8).Contains q →
    ∀ i < 8, physicalAt q ≠ address (physicalAt a) i

theorem Loaded.writeLayout {l s} (h : Loaded l s) : WriteLayout s.buffers s.physicalAt :=
  ⟨h.physicalWrite, h.writableNoSynonym⟩

private theorem address_next (base : Address) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem address_cover {b a : Address} (h : (Baseline.Region.mk b 8).Contains a) :
    ∃ j < 8, a = address b j := by
  let j := a.toNat - b.toNat
  have bound : j < 8 := by
    change b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + 8 at h
    omega
  refine ⟨j, bound, BitVec.eq_of_toNat_eq ?_⟩
  simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow]
  have small : j < 18446744073709551616 := by omega
  rw [Nat.mod_eq_of_lt small]
  have eq : b.toNat + j = a.toNat := by
    change b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + 8 at h
    omega
  rw [eq, Nat.mod_eq_of_lt a.isLt]

theorem read8_outside (m : Guest) (b : Buffers) (layout : WriteLayout b m.physicalAt)
    (a q v : Address) (found : a ∈ writeAddresses b) (apart : ∀ i < 8, q ≠ address a i) :
    (m.write64 a v).read8 q = m.read8 q := by
  have noInside : ¬ (Baseline.Region.mk a 8).Contains q := by
    intro inWord
    obtain ⟨i, hi, eq⟩ := address_cover inWord
    exact apart i hi eq
  have different : ∀ i < 8, (m.physicalAt q).toNat ≠ (address (m.physicalAt a) i).toNat :=
    fun i hi eq => layout.noAlias a found q noInside i hi (BitVec.eq_of_toNat_eq eq)
  change ((patchWord m.machine (m.physicalAt a) v).mem[(m.physicalAt q).toNat]?).getD 0 =
    (m.machine.mem[(m.physicalAt q).toNat]?).getD 0
  rw [patchWord_outside _ _ _ _ different]

private theorem mapped_congr (m n : LinuxMapping) (a : Address) (width : Nat)
    (h : ∀ j < width, m.byteAt (address a j) = n.byteAt (address a j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have current : m.byteAt a = n.byteAt a := by simpa [address] using h 0 (by omega)
    cases width with
    | zero => exact current
    | succ width =>
      simp only [mappedBytes]
      rw [current]
      congr 1
      apply ih
      intro k hk
      have repl : address (a + 1#64) k = address a (k+1) := by
        change address (address a 1) k = _
        rw [address_next, Nat.add_comm]
      rw [repl]
      exact h _ (by omega)

private theorem assembleWord (m : Guest) (a v : Address)
    (h : ∀ j < 8, m.read8 (address a j) = (v >>> (8*j)).setWidth 8) : m.read64 a = v := by
  let mapping := {m.mapping with byteAt := byte m}
  change mappedBytes mapping a 8 = _
  have zero : a = address a 0 := by simp [address]
  have next (j : Nat) : address a j + 1#64 = address a (j+1) := nextAddress a j 1
  conv => lhs; arg 2; rw [zero]
  simp only [mappedBytes, mapping, next, Nat.reduceAdd]
  change ∀ j < 8, byte m (address a j) = (v >>> (8*j)).setWidth 8 at h
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
  repeat rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  simp

theorem read64_written (m : Guest) (b : Buffers) (layout : WriteLayout b m.physicalAt)
    (a v : Address) (found : a ∈ writeAddresses b) :
    (m.write64 a v).read64 a = v := by
  apply assembleWord
  intro j hj
  change ((patchWord m.machine (m.physicalAt a) v).mem[(m.physicalAt (address a j)).toNat]?).getD 0 = _
  rw [layout.bytes a found j hj]
  unfold address
  rw [patchWord_byte m.machine (m.physicalAt a) v j hj]
  rfl

theorem read64_outside (m : Guest) (b : Buffers) (layout : WriteLayout b m.physicalAt)
    (a q v : Address) (found : a ∈ writeAddresses b)
    (apart : ∀ i j, i < 8 → j < 8 → address q i ≠ address a j) :
    (m.write64 a v).read64 q = m.read64 q := by
  apply mapped_congr
  intro i hi
  exact read8_outside m b layout a (address q i) v found (fun j hj => apart i j hi hj)

theorem read64_entry {l s} (h : Loaded l s) (a : Address) (found : a ∈ readAddresses s.buffers) :
    s.read64 a = mappedBytes s.mapping a 8 := by
  apply mapped_congr
  intro j hj
  exact (h.mappingRead a found j hj).symm

theorem readState_entry {l s} (h : Loaded l s) :
    readState s.read64 s.buffers = (publicKey l s).state := by
  unfold publicKey readState
  congr 1 <;> apply read64_entry h <;>
    simp [readAddresses, streamSeenOffset, streamFinalOffset, streamMaxOffset,
      connectionSeenOffset, connectionMaxOffset]

end Quic.RxLimits.RISCV64

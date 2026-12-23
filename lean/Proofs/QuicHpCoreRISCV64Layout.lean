import Proofs.QuicHpCoreRISCV64Launch
import Proofs.QuicHpCoreLayout
import Proofs.QuicTlsHashRISCV64Readback
noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}
open Quic.HpMask (zeroInput)
open Crypto.HMACSHA256 (EncodedByteList)

attribute [local irreducible] Arm64.Memory.read64

theorem Issued.layout (h : Issued p base s t) (m : Arm64.Memory)
    (agree : ∀ a, m.read64 a = rd p t a) :
    CtrLayout m.read64 (slot s 14) (slot s 19) (slot s 24)
      (rd p s (sample s)) (rd p s (sample s+8)) := by
  have next (i j : Nat) : slot s i + BitVec.ofNat 64 (8*j) = slot s (i+j) := by
    unfold slot
    rw [Nat.mul_add]
    exact offsetPlus ..
  constructor
  · rw [agree]
    exact h.saved 14 40 (by simp [headerWords,counterWords])
  · rw [agree,show slot s 14 + 8 = slot s 15 from next 14 1]
    exact h.saved 15 24 (by simp [headerWords,counterWords])
  · rw [agree,show slot s 14 + 16 = slot s 16 from next 14 2]
    exact h.saved 16 16 (by simp [headerWords,counterWords])
  · rw [agree,show slot s 14 + 24 = slot s 17 from next 14 3]
    exact h.saved 17 0 (by simp [headerWords,counterWords])
  · rw [agree,show slot s 14 + 32 = slot s 18 from next 14 4]
    exact h.saved 18 0 (by simp [headerWords,counterWords])
  · rw [agree]
    exact h.saved 19 40 (by simp [headerWords,counterWords])
  · rw [agree]
    have low : offset (sample s) 0 = sample s := by simp [offset]
    rw [← low]
    exact h.saved 24 (rd p s (offset (sample s) 0)) (by simp [headerWords,counterWords])
  · rw [agree,show slot s 24 + 8 = slot s 25 from next 24 1]
    exact h.saved 25 (rd p s (offset (sample s) 8)) (by simp [headerWords,counterWords])

theorem Issued.inputs (h : Issued p base s t) (e : Entry p base s perm)
    (m : Arm64.Memory) (agree : ∀ a, m.read64 a = rd p t a)
    (read : ∀ a, m.read8 a = (view p t).byteAt a) :
    EncodedByteList m (slot s 14) zeroInput ∧
    m.read64 (slot s 19) = 40 ∧
    (∀ i : Fin 16, m.read8 (atByte (key s) i.val) = (view p s).byteAt (atByte (key s) i.val)) ∧
    (∀ i : Fin 16, m.read8 (atByte (slot s 24) i.val) = (view p s).byteAt (atByte (sample s) i.val)) := by
  have layout := h.layout m agree
  refine ⟨layout.encoded,layout.capacity,?_,?_⟩
  · intro i
    rw [read]
    exact h.memory.same _ (fun hit => e.buffers.key.apart _ (inside e.buffers.key.bound i.isLt) (narrow e hit))
  · intro i
    rw [bytePair _ _ i,layout.low,layout.high]
    split
    · next front => exact mapped_octet _ _ _ front
    · next back =>
      have eq : atByte (sample s) i.val = atByte (atByte (sample s) 8) (i.val-8) := by
        rw [plus,show 8+(i.val-8) = i.val by omega]
      rw [eq]
      exact mapped_octet _ _ _ (by omega)

#print axioms Issued.inputs

end Quic.HpCore.RISCV64

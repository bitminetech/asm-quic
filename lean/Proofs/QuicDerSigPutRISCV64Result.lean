import Proofs.QuicDerSigPutRISCV64Finish
import Proofs.QuicDerSigPutRISCV64Parts

set_option maxHeartbeats 2000000

namespace Quic.DerSigPut.RISCV64
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Address)
open Quic.DerIntPut (address address_add address_nat contains_address contains_subregion region slice slice_ext)
open Quic.Put24.Contract (Load)
open Quic.DerIntPut.RISCV64 (Guest liveByte view)

theorem memoryResult {l : Load .linuxRV} {s : Guest} {m : RAMMachine}
    (entry : Loaded l s) (encoded : PairBytes s (key l s) m) :
    let p := key l s
    let t := signatureMemory s p m
    let input := slice (liveByte s s.machine) p.src 64
    let message := reference input
    mappedBytes (view s t) p.written 8 = BitVec.ofNat 64 message.length ∧
    slice (liveByte s t) p.dst message.length = message ∧
    (∀ a, ¬ (region p.dst message.length).Contains a → ¬ p.writtenWord.Contains a →
      ¬ (p.stackWritable .linuxRV).Contains a → (liveByte s t) a = (liveByte s s.machine) a) := by
  dsimp only
  let p := key l s
  let n := p.r.bytes + p.s.bytes
  let m0 := patchRAM m (s.physicalAt p.dst) 0x30
  let m1 := patchRAM m0 (s.physicalAt (address p.dst 1)) (BitVec.ofNat 8 n)
  let t := signatureMemory s p m
  let W := fun a => (region p.dst 2).Contains a ∨ p.writtenWord.Contains a
  have rl : (Quic.DerIntPut.reference (slice (liveByte s s.machine) p.src 32)).length = p.r.bytes :=
    (scalar_size (Quic.DerIntPut.length_slice (liveByte s s.machine) p.src 32)).1
  have sl : (Quic.DerIntPut.reference (slice (liveByte s s.machine) (address p.src 32) 32)).length = p.s.bytes :=
    (scalar_size (Quic.DerIntPut.length_slice (liveByte s s.machine) (address p.src 32) 32)).1
  have rcap : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice (liveByte s s.machine) p.src 32)).2.2
  have scap : p.s.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice (liveByte s s.machine) (address p.src 32) 32)).2.2
  have total : (reference (slice (liveByte s s.machine) p.src 64)).length = n + 2 := by
    rw [referenceMemory]
    simp only [List.length_append, List.length_cons, List.length_nil]
    rw [rl, sl]
    unfold n
    omega
  have valid : (region p.dst 72).Valid := entry.geometry.valuesValid.2.1
  have small : (region p.dst 2).Valid := by
    change p.dst.toNat + 2 ≤ 2^64
    change p.dst.toNat + 72 ≤ 2^64 at valid
    omega
  have first : p.destination.Contains p.dst := by
    have h := contains_address valid (show 0 < 72 by decide)
    rwa [Quic.DerIntPut.address_zero] at h
  have next : p.destination.Contains (address p.dst 1) := contains_address valid (by decide)
  have w0 : ByteFrame s W m m0 := by
    intro a no
    have diff : a ≠ p.dst := by
      intro same
      subst a
      apply no
      left
      have this := contains_address small (show 0 < 2 by decide)
      rwa [Quic.DerIntPut.address_zero] at this
    rw [show m0 = patchRAM m (s.physicalAt p.dst) 0x30 from rfl,
      readByteWrite entry m _ _ _ (.inl first), if_neg diff]
  have w1 : ByteFrame s W m0 m1 := by
    intro a no
    have diff : a ≠ address p.dst 1 := fun eq => no (.inl (eq ▸ contains_address small (show 1 < 2 by decide)))
    rw [show m1 = patchRAM m0 (s.physicalAt (address p.dst 1)) (BitVec.ofNat 8 n) from rfl,
      readByteWrite entry m0 _ _ _ (.inl next), if_neg diff]
  have wt : ByteFrame s p.writtenWord.Contains m1 t :=
    patchWordFrame entry m1 p.written (BitVec.ofNat 64 (n + 2)) (entry.physicalWord _ (.inl rfl))
      (fun _ i => .inr (.inl (contains_address entry.geometry.valuesValid.2.2 i))) entry.geometry.valuesValid.2.2
  have all : ByteFrame s W m t := w0.trans (w1.trans (fun a h => wt a (fun hc => h (.inr hc))))
  have dstNotCount (i : Nat) (hi : i < 72) : ¬ p.writtenWord.Contains (address p.dst i) :=
    fun h => entry.geometry.outputDisjoint.1 _ (contains_address valid hi) h
  have tag : (liveByte s t) p.dst = 0x30 := by
    have h := dstNotCount 0 (by decide)
    rw [Quic.DerIntPut.address_zero] at h
    have apart : p.dst ≠ address p.dst 1 := by
      have eq1 := address_nat valid (show 1 < 72 by decide)
      intro eq
      rw [← eq] at eq1
      omega
    rw [wt _ h]
    rw [show m1 = patchRAM m0 (s.physicalAt (address p.dst 1)) (BitVec.ofNat 8 n) from rfl,
      readByteWrite entry m0 _ _ _ (.inl next), if_neg apart,
      show m0 = patchRAM m (s.physicalAt p.dst) 0x30 from rfl,
      readByteWrite entry m _ _ _ (.inl first), if_pos rfl]
  have length : (liveByte s t) (address p.dst 1) = BitVec.ofNat 8 n := by
    rw [wt _ (dstNotCount 1 (by decide))]
    rw [show m1 = patchRAM m0 (s.physicalAt (address p.dst 1)) (BitVec.ofNat 8 n) from rfl,
      readByteWrite entry m0 _ _ _ (.inl next), if_pos rfl]
  have body (i : Nat) (lo : 2 ≤ i) (hi : i < 72) :
      (liveByte s t) (address p.dst i) = (liveByte s m) (address p.dst i) := by
    apply all
    intro touched
    rcases touched with head | cnt
    · change p.dst.toNat ≤ (address p.dst i).toNat ∧ (address p.dst i).toNat < p.dst.toNat + 2 at head
      rw [address_nat valid hi] at head
      omega
    · exact dstNotCount i hi cnt
  refine ⟨?_, ?_, ?_⟩
  · rw [total]
    exact wordReadBack s m1 p.written (BitVec.ofNat 64 (n + 2)) (entry.physicalWord _ (.inl rfl))
  · apply encodeFromParts
    · exact tag
    · rw [rl, sl]
      exact length
    · rw [rl, ← encoded.1]
      apply slice_ext
      intro i hi
      rw [address_add]
      exact body (2 + i) (by omega) (by omega)
    · rw [rl, sl, ← encoded.2.1]
      apply slice_ext
      intro i hi
      rw [address_add]
      exact body (2 + p.r.bytes + i) (by omega) (by omega)
  · intro a untouched cnt stack
    rw [total] at untouched
    have noHdr : ¬ (region p.dst 2).Contains a := fun h =>
      untouched (Quic.DerIntPut.contains_mono (by omega) h)
    have validBody : (region p.dst (n + 2)).Valid := by
      change p.dst.toNat + (n + 2) ≤ 2^64
      change p.dst.toNat + 72 ≤ 2^64 at valid
      unfold n
      omega
    have noBody : ¬ (region (address p.dst 2) n).Contains a := fun h =>
      untouched (contains_subregion validBody
        (show 2 < n + 2 by have h : 3 ≤ p.r.bytes := (scalar_size
          (Quic.DerIntPut.length_slice (liveByte s s.machine) p.src 32)).2.1; unfold n; omega)
        (by omega) h)
    exact (all a (fun writes => writes.elim noHdr cnt)).trans
      (encoded.2.2 a (fun writes => writes.elim noBody stack))

end Quic.DerSigPut.RISCV64

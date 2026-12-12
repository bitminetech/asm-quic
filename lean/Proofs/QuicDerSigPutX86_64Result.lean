import Proofs.QuicDerSigPutX86_64Ready
import Proofs.QuicDerSigPutX86_64Parts

set_option maxHeartbeats 2000000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (address address_add address_nat contains_address contains_subregion region slice slice_ext)
open Quic.Put24.Contract (Load)
open Quic.DerIntPut.X86_64 (ByteFrame)

def OutputMemory (p : Public) (m : Mem) : Mem :=
  let n := p.r.bytes + p.s.bytes
  ((m.writeSize .b p.dst 0x30).writeSize .b (address p.dst 1) (BitVec.ofNat 64 n &&& 255)).writeSize .q
    p.written (BitVec.ofNat 64 (n+2))

theorem memoryResult {os : OS} {l : Load os.profile} {s : Guest} {m : Mem}
    (entry : Loaded os l s) (encoded : PairBytes os (key (os := os) l s) s.cpu.mem m) :
    let p := key (os := os) l s
    let t := OutputMemory p m
    let input := slice s.cpu.mem.read p.src 64
    let message := reference input
    t.readSize .q p.written = BitVec.ofNat 64 message.length ∧
    slice t.read p.dst message.length = message ∧
    (∀ a, ¬ (region p.dst message.length).Contains a → ¬ p.writtenWord.Contains a →
      ¬ (p.stackWritable os.profile).Contains a → t.read a = s.cpu.mem.read a) := by
  dsimp only
  let p := key (os := os) l s
  let n := p.r.bytes + p.s.bytes
  let m0 := m.writeSize .b p.dst 0x30
  let m1 := m0.writeSize .b (address p.dst 1) (BitVec.ofNat 64 n &&& 255)
  let t := OutputMemory p m
  let W := fun a => (region p.dst 2).Contains a ∨ p.writtenWord.Contains a
  have rl : (Quic.DerIntPut.reference (slice s.cpu.mem.read p.src 32)).length = p.r.bytes :=
    (scalar_size (Quic.DerIntPut.length_slice s.cpu.mem.read p.src 32)).1
  have sl : (Quic.DerIntPut.reference (slice s.cpu.mem.read (address p.src 32) 32)).length = p.s.bytes :=
    (scalar_size (Quic.DerIntPut.length_slice s.cpu.mem.read (address p.src 32) 32)).1
  have rcap : p.r.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice s.cpu.mem.read p.src 32)).2.2
  have scap : p.s.bytes ≤ 35 := (scalar_size (Quic.DerIntPut.length_slice s.cpu.mem.read (address p.src 32) 32)).2.2
  have total : (reference (slice s.cpu.mem.read p.src 64)).length = n+2 := by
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
  have w0 : ByteFrame W m m0 := by
    apply ByteFrame.byte
    left
    have this := contains_address small (show 0 < 2 by decide)
    rwa [Quic.DerIntPut.address_zero] at this
  have w1 : ByteFrame W m0 m1 :=
    ByteFrame.byte (.inl (contains_address small (show 1 < 2 by decide)))
  have wt : ByteFrame p.writtenWord.Contains m1 t :=
    ByteFrame.word (fun _ i => contains_address entry.geometry.valuesValid.2.2 i)
  have all : ByteFrame W m t := w0.trans (w1.trans (fun a h => wt a (fun hc => h (.inr hc))))
  have dstNotCount (i : Nat) (hi : i < 72) : ¬ p.writtenWord.Contains (address p.dst i) :=
    fun h => entry.geometry.outputDisjoint.1 _ (contains_address valid hi) h
  have tag : t.read p.dst = 0x30 := by
    have h := dstNotCount 0 (by decide)
    rw [Quic.DerIntPut.address_zero] at h
    have apart : p.dst ≠ address p.dst 1 := by
      have eq1 := address_nat valid (show 1 < 72 by decide)
      intro eq
      rw [← eq] at eq1
      omega
    rw [wt _ h]
    simp only [m1, m0, Quic.DerIntPut.X86_64.readByteWrite, if_neg apart, if_true]
    rfl
  have length : t.read (address p.dst 1) = BitVec.ofNat 8 n := by
    rw [wt _ (dstNotCount 1 (by decide))]
    simp only [m1, Quic.DerIntPut.X86_64.readByteWrite, if_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have smallN : n < 256 := by unfold n; omega
    have n64 : n % 2^64 = n := Nat.mod_eq_of_lt (by omega)
    rw [n64]
    change (n &&& (2^8-1)) % 2^8 = n % 2^8
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  have body (i : Nat) (lo : 2 ≤ i) (hi : i < 72) :
      t.read (address p.dst i) = m.read (address p.dst i) := by
    apply all
    intro touched
    rcases touched with head | cnt
    · change p.dst.toNat ≤ (address p.dst i).toNat ∧ (address p.dst i).toNat < p.dst.toNat + 2 at head
      rw [address_nat valid hi] at head
      omega
    · exact dstNotCount i hi cnt
  refine ⟨?_, ?_, ?_⟩
  · rw [total]
    exact readWordWrite m1 p.written (BitVec.ofNat 64 (n+2))
  · apply encodeFromParts
    · exact tag
    · rw [rl, sl]
      exact length
    · rw [rl, ← encoded.1]
      apply slice_ext
      intro i hi
      rw [address_add]
      exact body (2+i) (by omega) (by omega)
    · rw [rl, sl, ← encoded.2.1]
      apply slice_ext
      intro i hi
      rw [address_add]
      exact body (2+p.r.bytes+i) (by omega) (by omega)
  · intro a untouched cnt stack
    rw [total] at untouched
    have noHdr : ¬ (region p.dst 2).Contains a := fun h =>
      untouched (Quic.DerIntPut.contains_mono (by omega) h)
    have validBody : (region p.dst (n+2)).Valid := by
      change p.dst.toNat + (n+2) ≤ 2^64
      change p.dst.toNat + 72 ≤ 2^64 at valid
      unfold n
      omega
    have noBody : ¬ (region (address p.dst 2) n).Contains a := fun h =>
      untouched (contains_subregion validBody
        (show 2 < n+2 by have h : 3 ≤ p.r.bytes := (scalar_size
          (Quic.DerIntPut.length_slice s.cpu.mem.read p.src 32)).2.1; unfold n; omega)
        (by omega) h)
    exact (all a (fun writes => writes.elim noHdr cnt)).trans
      (encoded.2.2 a (fun writes => writes.elim noBody stack))

end Quic.DerSigPut.X86_64

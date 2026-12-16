import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicHandshakeCompleteX86Steps
import Expected.QuicHandshakeCompleteX86Invocation

namespace Quic.HandshakeComplete.Machine.X86_64

open X86 Quic.Baseline Quic.HandshakeComplete.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.HeapFree.Registered (inside)

open Quic.StreamAdvance.X86_64 (MemoryFrame address_inside)

theorem bytes_address (m : Mem) (a : Address) :
    bytes m a.toNat = UInt8.ofBitVec (m.read a) := by
  change (if a.toNat < 2^64 then _ else _) = _
  rw [if_pos a.isLt, BitVec.ofNat_toNat]
  simp

theorem address_inside (base : Address) {off length : Nat}
    (valid : (Region.mk base length).Valid) (lt : off < length) :
    (Region.mk base length).Contains (base + BitVec.ofNat 64 off) := by
  change base.toNat + length ≤ 2^64 at valid
  have fit : off < 2^64 := by omega
  have addFit : base.toNat + (BitVec.ofNat 64 off).toNat < 2^64 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    omega
  change base.toNat ≤ (base + BitVec.ofNat 64 off).toNat ∧
    (base + BitVec.ofNat 64 off).toNat < base.toNat + length
  rw [BitVec.toNat_add_of_lt addFit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  omega


theorem keep_state {allowed : Address → Prop} {m t : Mem} {p : Buffers}
    (h : MemoryFrame allowed m t) (valid : p.ram.Valid)
    (outside : ∀ a, p.ram.Contains a → ¬ allowed a) :
    ∀ i < p.extent, stateBytes (bytes t) p i = stateBytes (bytes m) p i := by
  intro i lt
  have bound : i + 1 ≤ p.extent := by omega
  have nat := offset_nat valid bound (by decide : 0 < 1)
  change (p.state + BitVec.ofNat 64 i).toNat = p.state.toNat + i at nat
  unfold stateBytes
  rw [← nat, bytes_address, bytes_address, h _ (outside _ (address_inside p.state valid lt))]

theorem read_arena (m : Mem) {p : Buffers} (valid : p.ram.Valid)
    {off : Nat} (fit : off + 8 ≤ p.extent) :
    (m.readSize .q (p.state + BitVec.ofNat 64 off)).toNat = readLE (stateBytes (bytes m) p) off 8 := by
  have nat := offset_nat valid fit (by decide : 0 < 8)
  change (p.state + BitVec.ofNat 64 off).toNat = p.state.toNat + off at nat
  rw [← Quic.HeapFree.X86_64.le64 _ _ (by
    rw [nat]
    change p.state.toNat + p.extent ≤ 2^64 at valid
    omega)]
  rw [nat]
  apply StreamDrop.readLE_agree
  intro j _
  unfold stateBytes
  rw [Nat.add_assoc]

end Quic.HandshakeComplete.Machine.X86_64

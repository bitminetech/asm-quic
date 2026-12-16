import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicHandshakeCompleteARM64Steps
import Expected.QuicHandshakeCompleteARM64Invocation

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64 Quic.Baseline Quic.HandshakeComplete.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.HeapFree.Registered (inside)

open Quic.StreamAdvance.ARM64 (MemoryFrame address_inside spAligned_of_mod)

theorem keep_image {allowed : Address → Prop} {m t : Memory} {base : Address}
    (h : MemoryFrame allowed m t) (loaded : HasImage base m)
    (outside : ∀ i < 128, ¬ allowed (base + BitVec.ofNat 64 i)) : HasImage base t := by
  intro i
  obtain ⟨aligned, executable, fetched⟩ := loaded i
  refine ⟨aligned, (h.executable _ _).trans executable, ?_⟩
  rw [← fetched, h.read32]
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply outside
  have bound : i.val < 32 := i.isLt
  omega

theorem bytes_address (m : Memory) (a : Address) :
    bytes m a.toNat = UInt8.ofBitVec (m.read8 a) := by
  change (if a.toNat < 2^64 then _ else _) = _
  rw [if_pos a.isLt, BitVec.ofNat_toNat]
  simp

theorem keep_state {allowed : Address → Prop} {m t : Memory} {p : Buffers}
    (h : MemoryFrame allowed m t) (valid : p.ram.Valid)
    (outside : ∀ a, p.ram.Contains a → ¬ allowed a) :
    ∀ i < p.extent, stateBytes (bytes t) p i = stateBytes (bytes m) p i := by
  intro i lt
  have bound : i + 1 ≤ p.extent := by omega
  have nat := offset_nat valid bound (by decide : 0 < 1)
  change (p.state + BitVec.ofNat 64 i).toNat = p.state.toNat + i at nat
  unfold stateBytes
  rw [← nat, bytes_address, bytes_address, h.outside _ (outside _ (address_inside p.state valid lt))]

theorem read_arena (m : Memory) {p : Buffers} (valid : p.ram.Valid)
    {off : Nat} (fit : off + 8 ≤ p.extent) :
    (m.read64 (p.state + BitVec.ofNat 64 off)).toNat = readLE (stateBytes (bytes m) p) off 8 := by
  have nat := offset_nat valid fit (by decide : 0 < 8)
  change (p.state + BitVec.ofNat 64 off).toNat = p.state.toNat + off at nat
  rw [← Quic.HeapAlloc.ARM64.le64 _ _ (by
    rw [nat]
    change p.state.toNat + p.extent ≤ 2^64 at valid
    omega)]
  rw [nat]
  apply StreamDrop.readLE_agree
  intro j _
  unfold stateBytes
  rw [Nat.add_assoc]
  rfl

end Quic.HandshakeComplete.Machine.ARM64

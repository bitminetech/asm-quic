import Proofs.QuicStreamDropRxX86Steps
import Proofs.QuicStreamDropRxView
import Proofs.QuicHeapFreeX86Memory
import Proofs.QuicHeapAllocX86Fetch

namespace Quic.StreamDropRx.X86_64

open X86 Quic.Baseline Quic.StreamDropRx.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.HeapFree.Registered (inside)

def MemoryFrame (allowed : Address → Prop) (m t : Mem) : Prop :=
  ∀ a, ¬ allowed a → t.read a = m.read a

theorem MemoryFrame.refl (allowed : Address → Prop) (m : Mem) : MemoryFrame allowed m m :=
  fun _ _ => rfl

theorem MemoryFrame.trans {allowed : Address → Prop} {m t u : Mem}
    (a : MemoryFrame allowed m t) (b : MemoryFrame allowed t u) : MemoryFrame allowed m u :=
  fun v h => (b v h).trans (a v h)

theorem MemoryFrame.weaken {allowed more : Address → Prop} {m t : Mem}
    (h : MemoryFrame allowed m t) (included : ∀ a, allowed a → more a) : MemoryFrame more m t :=
  fun a n => h a fun yes => n (included _ yes)

theorem MemoryFrame.word {allowed : Address → Prop} (m : Mem) (p v : Address)
    (permitted : ∀ i < 8, allowed (p + BitVec.ofNat 64 i)) :
    MemoryFrame allowed m (m.writeSize .q p v) :=
  fun q no => Quic.HeapAlloc.X86_64.writeN_other m p q v 8
    (fun i lt eq => no (eq ▸ permitted i lt))

theorem MemoryFrame.readN {allowed : Address → Prop} {m t : Mem}
    (h : MemoryFrame allowed m t) (a : Address) (width : Nat)
    (outside : ∀ i < width, ¬ allowed (a + BitVec.ofNat 64 i)) :
    t.readN a width = m.readN a width := by
  induction width generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.readN]
    rw [h a (by simpa using outside 0 (by omega)), ih]
    intro i lt
    rw [show a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i+1) by
      rw [BitVec.ofNat_add]
      bv_omega]
    exact outside (i+1) (by omega)

theorem MemoryFrame.read64 {allowed : Address → Prop} {m t : Mem}
    (h : MemoryFrame allowed m t) (a : Address)
    (outside : ∀ i < 8, ¬ allowed (a + BitVec.ofNat 64 i)) :
    t.readSize .q a = m.readSize .q a :=
  h.readN a 8 outside

theorem MemoryFrame.image {allowed : Address → Prop} {m t : Mem} {base : Address}
    {body : List UInt8} (h : MemoryFrame allowed m t) (loaded : readsImage m.read base body)
    (outside : ∀ i < body.length, ¬ allowed (base + BitVec.ofNat 64 i)) :
    readsImage t.read base body :=
  fun i hi => (h _ (outside i hi)).trans (loaded i hi)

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


theorem MemoryFrame.state {allowed : Address → Prop} {m t : Mem} {p : Buffers}
    (h : MemoryFrame allowed m t) (valid : p.stateRegion.Valid)
    (outside : ∀ a, p.stateRegion.Contains a → ¬ allowed a) :
    ∀ i < p.extent, stateBytes (bytes t) p i = stateBytes (bytes m) p i := by
  intro i lt
  have bound : i + 1 ≤ p.extent := by omega
  have nat := offset_nat valid bound (by decide : 0 < 1)
  change (p.state + BitVec.ofNat 64 i).toNat = p.state.toNat + i at nat
  unfold stateBytes
  rw [← nat, bytes_address, bytes_address, h _ (outside _ (address_inside p.state valid lt))]

theorem read_arena (m : Mem) {p : Buffers} (valid : p.stateRegion.Valid)
    {off : Nat} (fit : off + 8 ≤ p.extent) :
    (m.readSize .q (p.state + BitVec.ofNat 64 off)).toNat = readLE (stateBytes (bytes m) p) off 8 := by
  have nat := offset_nat valid fit (by decide : 0 < 8)
  change (p.state + BitVec.ofNat 64 off).toNat = p.state.toNat + off at nat
  rw [← Quic.HeapFree.X86_64.le64 _ _ (by
    rw [nat]
    change p.state.toNat + p.extent ≤ 2^64 at valid
    omega)]
  rw [nat]
  apply StreamDropRx.readLE_agree
  intro j _
  unfold stateBytes
  rw [Nat.add_assoc]

end Quic.StreamDropRx.X86_64

import Proofs.QuicStreamAdvanceARM64Runs
import Proofs.QuicStreamDropView
import Proofs.QuicHeapFreeARM64Memory

namespace Quic.StreamAdvance.ARM64

open Arm64 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.HeapFree.Registered (inside)

structure MemoryFrame (allowed : Address → Prop) (m t : Memory) : Prop where
  outside : ∀ a, ¬ allowed a → t.read8 a = m.read8 a
  perm : ∀ a, t.perm a = m.perm a
  readable : ∀ a width, m.canRead a width = true → t.canRead a width = true

theorem MemoryFrame.refl (allowed : Address → Prop) (m : Memory) : MemoryFrame allowed m m :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ h => h⟩

theorem MemoryFrame.trans {allowed : Address → Prop} {m t u : Memory}
    (a : MemoryFrame allowed m t) (b : MemoryFrame allowed t u) : MemoryFrame allowed m u :=
  ⟨fun v h => (b.outside v h).trans (a.outside v h), fun v => (b.perm v).trans (a.perm v),
    fun v w read => b.readable v w (a.readable v w read)⟩

theorem MemoryFrame.weaken {allowed more : Address → Prop} {m t : Memory}
    (h : MemoryFrame allowed m t) (included : ∀ a, allowed a → more a) : MemoryFrame more m t :=
  ⟨fun a n => h.outside a fun yes => n (included _ yes), h.perm, h.readable⟩

theorem perm_write8 (m : Memory) (p q : Address) (v : BitVec 8) :
    (m.write8 p v).perm q = m.perm q := by
  by_cases h : q = p
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases cell : m.cells p with
    | none => rfl
    | some c =>
      rcases c with ⟨perm, byte⟩
      cases perm <;> rfl
  · simp [Memory.perm, Memory.write8, h]

theorem perm_write32 (m : Memory) (p q : Address) (v : BitVec 32) :
    (m.write32 p v).perm q = m.perm q := by simp only [Memory.write32, perm_write8]

theorem perm_write64 (m : Memory) (p q : Address) (v : Address) :
    (m.write64 p v).perm q = m.perm q := by simp only [Memory.write64, perm_write8]

theorem MemoryFrame.word {allowed : Address → Prop} (m : Memory) (p v : Address)
    (inside : ∀ i < 8, allowed (p + BitVec.ofNat 64 i)) :
    MemoryFrame allowed m (m.write64 p v) :=
  ⟨fun q no => Quic.HeapAlloc.ARM64.read8_write64_other m p q v
    (fun i lt eq => no (eq ▸ inside i lt)), fun q => perm_write64 m p q v,
    fun q w hr => Quic.HeapAlloc.ARM64.readable_write64 m p q v w hr⟩

theorem MemoryFrame.writeable {allowed : Address → Prop} {m t : Memory}
    (h : MemoryFrame allowed m t) (a : Address) (width : Nat) :
    t.canWrite a width = m.canWrite a width := by
  simp only [Memory.canWrite]
  induction width generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm.eq_2, h.perm, ih]

theorem MemoryFrame.executable {allowed : Address → Prop} {m t : Memory}
    (h : MemoryFrame allowed m t) (a : Address) (width : Nat) :
    t.canExec a width = m.canExec a width := by
  simp only [Memory.canExec]
  induction width generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm.eq_2, h.perm, ih]

theorem MemoryFrame.read64 {allowed : Address → Prop} {m t : Memory}
    (h : MemoryFrame allowed m t) (a : Address)
    (outside : ∀ i < 8, ¬ allowed (a + BitVec.ofNat 64 i)) : t.read64 a = m.read64 a := by
  have eq (i : Nat) (hi : i < 8) :
      t.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i) := h.outside _ (outside i hi)
  simp only [Memory.read64, eq 7 (by decide), eq 6 (by decide), eq 5 (by decide),
    eq 4 (by decide), eq 3 (by decide), eq 2 (by decide), eq 1 (by decide),
    eq 0 (by decide)]

theorem MemoryFrame.read32 {allowed : Address → Prop} {m t : Memory}
    (h : MemoryFrame allowed m t) (a : Address)
    (outside : ∀ i < 4, ¬ allowed (a + BitVec.ofNat 64 i)) : t.read32 a = m.read32 a := by
  have eq (i : Nat) (hi : i < 4) :
      t.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i) := h.outside _ (outside i hi)
  simp only [Memory.read32, eq 3 (by decide), eq 2 (by decide), eq 1 (by decide),
    eq 0 (by decide)]

theorem MemoryFrame.wrapper {allowed : Address → Prop} {m t : Memory} {base : Address}
    (h : MemoryFrame allowed m t) (loaded : HasImage base m)
    (outside : ∀ i < 212, ¬ allowed (base + BitVec.ofNat 64 i)) : HasImage base t := by
  intro i
  obtain ⟨aligned, executable, fetched⟩ := loaded i
  refine ⟨aligned, (h.executable _ _).trans executable, ?_⟩
  rw [← fetched, h.read32]
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply outside
  have bound : i.val < 53 := i.isLt
  omega

theorem MemoryFrame.callee {allowed : Address → Prop} {m t : Memory} {base : Address}
    (h : MemoryFrame allowed m t) (loaded : Quic.HeapFree.ARM64.HasImage base m)
    (outside : ∀ i < 240, ¬ allowed (base + BitVec.ofNat 64 i)) :
    Quic.HeapFree.ARM64.HasImage base t := by
  intro i
  obtain ⟨aligned, executable, fetched⟩ := loaded i
  refine ⟨aligned, (h.executable _ _).trans executable, ?_⟩
  rw [← fetched, h.read32]
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply outside
  have bound : i.val < 60 := i.isLt
  omega

theorem bytes_address (m : Memory) (a : Address) :
    bytes m a.toNat = UInt8.ofBitVec (m.read8 a) := by
  change (if a.toNat < 2^64 then _ else _) = _
  rw [if_pos a.isLt, BitVec.ofNat_toNat]
  simp

theorem MemoryFrame.state {allowed : Address → Prop} {m t : Memory} {p : Buffers}
    (h : MemoryFrame allowed m t) (valid : p.stateRegion.Valid)
    (outside : ∀ a, p.stateRegion.Contains a → ¬ allowed a) :
    ∀ i < p.extent, stateBytes (bytes t) p i = stateBytes (bytes m) p i := by
  intro i lt
  have bound : i + 1 ≤ p.extent := by omega
  have nat := offset_nat valid bound (by decide : 0 < 1)
  change (p.state + BitVec.ofNat 64 i).toNat = p.state.toNat + i at nat
  unfold stateBytes
  rw [← nat, bytes_address, bytes_address, h.outside _ (outside _ (address_inside p.state valid lt))]

theorem read_arena (m : Memory) {p : Buffers} (valid : p.stateRegion.Valid)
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

theorem spAligned_of_mod (s : State) (h : s.sp.toNat % 16 = 0) : s.spAligned = true := by
  have eq : s.sp &&& 15#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change s.sp.toNat &&& (2^4-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  simp [State.spAligned, eq]

end Quic.StreamAdvance.ARM64

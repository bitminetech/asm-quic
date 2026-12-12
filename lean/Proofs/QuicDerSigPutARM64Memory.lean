import Proofs.QuicDerSigPutARM64Execution
import Proofs.QuicDerSigPutGeometry

namespace Quic.DerSigPut.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.DerIntPut (address address_add address_nat contains_address region)
open Quic.DerIntPut.ARM64 (storeOther permWrite permWrite8 readWordWrite)

structure MemFrame (allowed : Address → Prop) (m t : Memory) : Prop where
  outside : ∀ a, ¬ allowed a → t.read8 a = m.read8 a
  perm : ∀ a, t.perm a = m.perm a
  noLazy : ∀ a, m.isLazyFree a = false → t.isLazyFree a = false

theorem MemFrame.refl {allowed : Address → Prop} (m : Memory) : MemFrame allowed m m :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ h => h⟩

theorem MemFrame.trans {allowed : Address → Prop} {m t u : Memory}
    (first : MemFrame allowed m t) (second : MemFrame allowed t u) : MemFrame allowed m u :=
  ⟨fun a outside => (second.outside a outside).trans (first.outside a outside),
    fun a => (second.perm a).trans (first.perm a),
    fun a h => second.noLazy a (first.noLazy a h)⟩

theorem MemFrame.weaken {before after : Address → Prop} {m t : Memory}
    (frame : MemFrame before m t) (included : ∀ a, before a → after a) :
    MemFrame after m t :=
  ⟨fun a aNot => frame.outside a (fun h => aNot (included a h)), frame.perm, frame.noLazy⟩

private theorem writeNoLazy (m : Memory) (base a : Address) (v : BitVec 8)
    (h : m.isLazyFree a = false) : (m.write8 base v).isLazyFree a = false := by
  unfold Memory.isLazyFree at *
  by_cases addr : a = base
  · subst a
    simp only [Memory.write8]
    cases m.rawPerm base <;> rfl
  · simpa only [Memory.write8, if_neg addr] using h

theorem MemFrame.readable {allowed : Address → Prop} {m t : Memory}
    (frame : MemFrame allowed m t) (base : Address) (width : Nat)
    (readable : m.canRead base width = true) : t.canRead base width = true := by
  have live (n : Nat) (addr : Address) (h : m.allNoLazyFree addr n = true) :
      t.allNoLazyFree addr n = true := by
    induction n generalizing addr with
    | zero => rfl
    | succ n ih =>
      rw [Memory.allNoLazyFree.eq_2] at h ⊢
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp h
      have before : m.isLazyFree addr = false := by
        cases hl : m.isLazyFree addr <;> simp_all
      exact Bool.and_eq_true_iff.mpr ⟨by simp [frame.noLazy addr before], ih _ rest⟩
  have permissions (n : Nat) (addr : Address) :
      t.allPerm (fun x => x.r) addr n = m.allPerm (fun x => x.r) addr n := by
    induction n generalizing addr with
    | zero => rfl
    | succ n ih => simp only [Memory.allPerm.eq_2, frame.perm, ih]
  unfold Memory.canRead at *
  obtain ⟨permission, noLazy⟩ := Bool.and_eq_true_iff.mp readable
  exact Bool.and_eq_true_iff.mpr
    ⟨by rwa [permissions], live width base noLazy⟩

theorem MemFrame.word {allowed : Address → Prop} (m : Memory) (a v : Address)
    (within : ∀ i < 8, allowed (address a i)) : MemFrame allowed m (m.write64 a v) := by
  refine ⟨?_, fun p => permWrite m a p v, ?_⟩
  intro p excluded
  unfold Memory.read8
  rw [storeOther m a p v (fun i hi eq => excluded (eq ▸ within i hi))]
  · intro p hp
    unfold Memory.write64
    repeat apply writeNoLazy
    exact hp

theorem MemFrame.byte {allowed : Address → Prop} (m : Memory) (a : Address) (v : BitVec 8)
    (within : allowed a) : MemFrame allowed m (m.write8 a v) := by
  refine ⟨?_, fun p => permWrite8 m a p v, fun p => writeNoLazy m a p v⟩
  intro p excluded
  have apart : p ≠ a := fun eq => excluded (eq ▸ within)
  rw [Quic.DerIntPut.ARM64.readByteWrite, if_neg apart]

theorem MemFrame.readWord {allowed : Address → Prop} {m t : Memory}
    (frame : MemFrame allowed m t) (a : Address)
    (outside : ∀ i < 8, ¬ allowed (address a i)) : t.read64 a = m.read64 a := by
  have same (i : Nat) (hi : i < 8) : t.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i) :=
    frame.outside _ (outside i hi)
  unfold Memory.read64
  simp only [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

theorem MemFrame.fetchWord {allowed : Address → Prop} {m t : Memory}
    (frame : MemFrame allowed m t) (a : Address)
    (outside : ∀ i < 4, ¬ allowed (address a i)) : t.read32 a = m.read32 a := by
  have same (i : Nat) (hi : i < 4) : t.read8 (a + BitVec.ofNat 64 i) = m.read8 (a + BitVec.ofNat 64 i) :=
    frame.outside _ (outside i hi)
  unfold Memory.read32
  simp only [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide)]

theorem MemFrame.image {allowed : Address → Prop} {m t : Memory}
    (frame : MemFrame allowed m t) {base : Address} (loaded : HasImage base m)
    (outside : ∀ i < imageARM64.length, ¬ allowed (address base i)) : HasImage base t := by
  intro i
  obtain ⟨aligned, executable, code⟩ := loaded i
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, Memory.allPerm, frame.perm] using executable
  · rw [← code, frame.fetchWord]
    intro j hj
    rw [address_add]
    apply outside
    have bound : i.val < 28 := i.isLt
    change 4 * i.val + j < 112
    omega

theorem MemFrame.integer {allowed : Address → Prop} {m t : Memory}
    (frame : MemFrame allowed m t) {base : Address} (loaded : Quic.DerIntPut.ARM64.HasImage base m)
    (outside : ∀ i < 120, ¬ allowed (address base i)) :
    Quic.DerIntPut.ARM64.HasImage base t := by
  intro i
  obtain ⟨aligned, executable, code⟩ := loaded i
  refine ⟨aligned, ?_, ?_⟩
  · simpa only [Memory.canExec, Memory.allPerm, frame.perm] using executable
  · rw [← code, frame.fetchWord]
    intro j hj
    change ¬ allowed (address (address base (4 * i.val)) j)
    rw [address_add]
    apply outside
    have bound : i.val < 30 := i.isLt
    omega

end Quic.DerSigPut.ARM64

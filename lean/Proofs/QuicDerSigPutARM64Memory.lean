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

theorem MemFrame.refl {allowed : Address → Prop} (m : Memory) : MemFrame allowed m m :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem MemFrame.trans {allowed : Address → Prop} {m t u : Memory}
    (first : MemFrame allowed m t) (second : MemFrame allowed t u) : MemFrame allowed m u :=
  ⟨fun a outside => (second.outside a outside).trans (first.outside a outside),
    fun a => (second.perm a).trans (first.perm a)⟩

theorem MemFrame.word {allowed : Address → Prop} (m : Memory) (a v : Address)
    (within : ∀ i < 8, allowed (address a i)) : MemFrame allowed m (m.write64 a v) := by
  refine ⟨?_, fun p => permWrite m a p v⟩
  intro p excluded
  unfold Memory.read8
  rw [storeOther m a p v (fun i hi eq => excluded (eq ▸ within i hi))]

theorem MemFrame.byte {allowed : Address → Prop} (m : Memory) (a : Address) (v : BitVec 8)
    (within : allowed a) : MemFrame allowed m (m.write8 a v) := by
  refine ⟨?_, fun p => permWrite8 m a p v⟩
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

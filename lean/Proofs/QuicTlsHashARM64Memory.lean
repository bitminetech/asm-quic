import Models.QuicTlsHashARM64
namespace Quic.TlsHash.ARM64
open Arm64

theorem allPerm_agrees (m n : Memory) (base : BitVec 64) (width : Nat)
    (f : Option Perm → Bool)
    (h : ∀ i < width, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    n.allPerm f base width = m.allPerm f base width := by
  induction width generalizing base with
  | zero => rfl
  | succ w ih =>
    have first : n.cells base = m.cells base := by simpa using h 0 (by omega)
    have rest : ∀ i < w, n.cells ((base + 1#64) + BitVec.ofNat 64 i) = m.cells ((base + 1#64) + BitVec.ofNat 64 i) := by
      intro i hi
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] using h (i + 1) (by omega)
    simp only [Memory.allPerm, Memory.perm, first]
    rw [ih _ rest]

theorem lazy_agrees (m n : Memory) (base : BitVec 64) (width : Nat)
    (h : ∀ i < width, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    n.allNoLazyFree base width = m.allNoLazyFree base width := by
  induction width generalizing base with
  | zero => rfl
  | succ w ih =>
    have first : n.cells base = m.cells base := by simpa using h 0 (by omega)
    have rest : ∀ i < w, n.cells ((base + 1#64) + BitVec.ofNat 64 i) = m.cells ((base + 1#64) + BitVec.ofNat 64 i) := by
      intro i hi
      simpa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm] using h (i + 1) (by omega)
    simp only [Memory.allNoLazyFree, Memory.isLazyFree, first]
    rw [ih _ rest]

theorem read_agrees (m n : Memory) (base : BitVec 64) (width : Nat)
    (h : ∀ i < width, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    n.canRead base width = m.canRead base width := by
  simp [Memory.canRead, allPerm_agrees m n base width _ h, lazy_agrees m n base width h]

theorem read32_agrees (m n : Memory) (base : BitVec 64)
    (h : ∀ i < 4, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    n.read32 base = m.read32 base := by
  simp only [Memory.read32, Memory.read8]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)]

theorem fetch_agrees (m n : Memory) (image pc : BitVec 64)
    (h : ∀ i < 4, n.cells (pc + BitVec.ofNat 64 i) = m.cells (pc + BitVec.ofNat 64 i)) :
    (program image).fetchMem n pc = (program image).fetchMem m pc := by
  simp only [Program.fetchMem, Memory.canExec, allPerm_agrees m n pc 4 _ h, read32_agrees m n pc h]
  rfl

theorem read64_agrees (m n : Memory) (base : BitVec 64)
    (h : ∀ i < 8, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    n.read64 base = m.read64 base := by
  simp only [Memory.read64, Memory.read8]
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem bytes_agree (m n : Memory) (base : BitVec 64) (count : Nat)
    (h : ∀ i < count, n.cells (base + BitVec.ofNat 64 i) = m.cells (base + BitVec.ofNat 64 i)) :
    bytes n base count = bytes m base count := by
  unfold bytes
  congr 1
  apply List.map_congr_left
  intro i hi
  have bound : i < count := by simpa using hi
  simp [Memory.read8, h i bound]
end Quic.TlsHash.ARM64

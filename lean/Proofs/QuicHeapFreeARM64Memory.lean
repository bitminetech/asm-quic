import Proofs.QuicHeapFreeARM64Effect
import Proofs.QuicHeapFreeHistory
import Proofs.QuicHeapAllocARM64Memory

namespace Quic.HeapFree.ARM64

open Arm64 Quic.Baseline Registered
open Quic.HeapAlloc (readLE)
open Quic.HeapAlloc.ARM64 (writable_write32 writable_write64 readable_write32 readable_write64 le32 le64)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)

private theorem perm_write8 (m : Memory) (a q : Word) (v : BitVec 8) :
    (m.write8 a v).perm q = m.perm q := by
  by_cases eq : q = a
  · subst q
    unfold Memory.perm Memory.write8 Memory.rawPerm
    simp only [ite_true]
    cases h : m.cells a with
    | none => rfl
    | some cell =>
      rcases cell with ⟨p, byte⟩
      cases p <;> rfl
  · simp [Memory.perm, Memory.write8, eq]

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Word)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

def CodeApart (base addr : Word) (width : Nat) : Prop :=
  ∀ i, i < width → ∀ j, j < image.length →
    addr + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

set_option maxRecDepth 3000 in
private theorem image_write8 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 1) (byte : BitVec 8) :
    HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, executable, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have distinct (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    have bound : i.val < 60 := i.isLt
    have away := apart 0 (by decide) (4 * i.val + j) (by change 4 * i.val + j < 240; omega)
    simpa using away
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, distinct j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = words[i.val]
  have sameWord : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  have sameExec : (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp [Memory.canExec, allPerm_write8]
  exact ⟨align, sameExec.trans executable, sameWord.trans word⟩

private theorem apartByte {base pointer : Word} {width : Nat}
    (apart : CodeApart base pointer width) (i : Nat) (hi : i < width) :
    CodeApart base (pointer + BitVec.ofNat 64 i) 1 := by
  intro k hk j hj
  have : k = 0 := by omega
  subst k
  simpa using apart i hi j hj

theorem image_write32 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 4) (value : BitVec 32) :
    HasImage base (m.write32 pointer value) := by
  simp only [Memory.write32]
  refine image_write8 ?_ (apartByte apart 3 (by decide)) _
  refine image_write8 ?_ (apartByte apart 2 (by decide)) _
  refine image_write8 ?_ (apartByte apart 1 (by decide)) _
  exact image_write8 loaded (apartByte apart 0 (by decide)) _

theorem image_write64 {base pointer : Word} {m : Memory}
    (loaded : HasImage base m) (apart : CodeApart base pointer 8) (value : Word) :
    HasImage base (m.write64 pointer value) := by
  simp only [Memory.write64]
  refine image_write8 ?_ (apartByte apart 7 (by decide)) _
  refine image_write8 ?_ (apartByte apart 6 (by decide)) _
  refine image_write8 ?_ (apartByte apart 5 (by decide)) _
  refine image_write8 ?_ (apartByte apart 4 (by decide)) _
  refine image_write8 ?_ (apartByte apart 3 (by decide)) _
  refine image_write8 ?_ (apartByte apart 2 (by decide)) _
  refine image_write8 ?_ (apartByte apart 1 (by decide)) _
  exact image_write8 loaded (apartByte apart 0 (by decide)) _


def ptr (p : Buffers) (offset : Nat) : Word := p.state + BitVec.ofNat 64 offset

theorem state_fits {p : Buffers} (l : Leases p image.length 0)
    {d width : Nat} (fit : d + width ≤ p.extent) (pos : 0 < width) :
    inside p.stateRegion (ptr p d) width :=
  Quic.HeapAlloc.Registered.inside_offset (l.valid _ (by simp)) fit pos

theorem state_apart {p : Buffers} (l : Leases p image.length 0)
    {a : Word} {width : Nat} (fit : inside p.stateRegion a width) :
    CodeApart p.entry a width := by
  intro i wi j jt eq
  have read : p.stateRegion.Contains (a + BitVec.ofNat 64 i) :=
    offset_in (l.valid _ (by simp)) fit wi
  have text : (Region.mk p.entry image.length).Contains (p.entry + BitVec.ofNat 64 j) :=
    offset_in (l.valid _ (by simp)) (a := p.entry) (w := image.length)
      ⟨Nat.le_refl _, Nat.le_refl _⟩ jt
  exact l.stateApart _ (by simp) _ read (eq.symm ▸ text)

structure RAM (p : Buffers) (m : Memory) : Prop where
  leases : Leases p image.length 0
  image : HasImage p.entry m
  read : ∀ v w, inside p.stateRegion v w ∨ inside p.offsetRegion v w → m.canRead v w = true
  write : ∀ v w, inside p.stateRegion v w → m.canWrite v w = true

theorem ram_entry {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) : RAM (buffers load.actualEntry a) a.initial.mem :=
  ⟨e.leases, e.image, e.readable, e.writable⟩

theorem RAM.read_state {p : Buffers} {m : Memory} (scope : RAM p m)
    {d width : Nat} (fit : d + width ≤ p.extent) (pos : 0 < width) :
    m.canRead (ptr p d) width = true :=
  scope.read _ _ (Or.inl (state_fits scope.leases fit pos))

theorem RAM.write_state {p : Buffers} {m : Memory} (scope : RAM p m)
    {d width : Nat} (fit : d + width ≤ p.extent) (pos : 0 < width) :
    m.canWrite (ptr p d) width = true :=
  scope.write _ _ (state_fits scope.leases fit pos)

theorem RAM.after32 {p : Buffers} {m : Memory} (scope : RAM p m) {a : Word}
    (fit : inside p.stateRegion a 4) (v : BitVec 32) :
    RAM p (m.write32 a v) :=
  ⟨scope.leases, image_write32 scope.image (state_apart scope.leases fit) v,
    fun _ _ h => readable_write32 _ _ _ _ _ (scope.read _ _ h),
    fun _ _ h => (writable_write32 _ _ _ _ _).trans (scope.write _ _ h)⟩

theorem RAM.after64 {p : Buffers} {m : Memory} (scope : RAM p m) {a : Word}
    (fit : inside p.stateRegion a 8) (v : Word) :
    RAM p (m.write64 a v) :=
  ⟨scope.leases, image_write64 scope.image (state_apart scope.leases fit) v,
    fun _ _ h => readable_write64 _ _ _ _ _ (scope.read _ _ h),
    fun _ _ h => (writable_write64 _ _ _ _ _).trans (scope.write _ _ h)⟩

theorem read_state64 {p : Buffers} {m : Memory} (scope : RAM p m)
    {d : Nat} (fit : d + 8 ≤ p.extent) :
    (m.read64 (ptr p d)).toNat = readLE (stateBytes (bytes m) p) d 8 := by
  have v : p.stateRegion.Valid := scope.leases.valid _ (by simp)
  have eq : (ptr p d).toNat = p.state.toNat + d := offset_nat v fit (by decide)
  have endFits : (ptr p d).toNat + 8 ≤ 2^64 := by
    rw [eq]
    change p.state.toNat + p.extent ≤ 2^64 at v
    omega
  rw [← le64 _ _ endFits]
  unfold readLE stateBytes
  rw [eq]
  congr 1

theorem read_state32 {p : Buffers} {m : Memory} (scope : RAM p m)
    {d : Nat} (fit : d + 4 ≤ p.extent) :
    (m.read32 (ptr p d)).toNat = readLE (stateBytes (bytes m) p) d 4 := by
  have v : p.stateRegion.Valid := scope.leases.valid _ (by simp)
  have eq : (ptr p d).toNat = p.state.toNat + d := offset_nat v fit (by decide)
  have endFits : (ptr p d).toNat + 4 ≤ 2^64 := by
    rw [eq]
    change p.state.toNat + p.extent ≤ 2^64 at v
    omega
  rw [← le32 _ _ endFits]
  unfold readLE stateBytes
  rw [eq]
  congr 1

theorem ptr_add (p : Buffers) (left right : Nat) :
    ptr p left + BitVec.ofNat 64 right = ptr p (left + right) := by
  unfold ptr
  rw [BitVec.add_assoc, BitVec.ofNat_add]

end Quic.HeapFree.ARM64

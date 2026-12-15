import Proofs.QuicStreamAdvanceX86Memory

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapAlloc (Write)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.HeapFree.Registered (inside returnPC)
open Quic.Put24.Contract (Load)

def frame (p : Buffers) : Address := p.sp - 48

theorem stackWrite_x86 (os : OS) (p : Buffers) : p.stackWrite os.profile = ⟨frame p, 48⟩ := by
  cases os <;> rfl

theorem stackRead_x86 (os : OS) (p : Buffers) : p.stackRead os.profile = ⟨frame p, 56⟩ := by
  cases os <;> rfl

theorem stackWritable_x86 (os : OS) : stackWritable os.profile = 48 := by cases os <;> rfl

theorem frame_nat {os : OS} {p : Buffers} (geo : Geometry os.profile p) :
    (frame p).toNat = p.sp.toNat - 48 := by
  have n := geo.stackNonWrapping
  rw [stackWritable_x86] at n
  unfold frame
  rw [BitVec.toNat_sub_of_le n]
  rfl

theorem frame_mod {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (aligned : p.sp.toNat % 16 = 8) : (frame p).toNat % 16 = 8 := by
  have n := geo.stackNonWrapping
  rw [stackWritable_x86] at n
  rw [frame_nat geo]
  omega

theorem stack_inside {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {off width : Nat} (fit : off + width ≤ 56) (positive : 0 < width) :
    inside (p.stackRead os.profile) (frame p + BitVec.ofNat 64 off) width := by
  have valid := geo.stackValid
  rw [stackRead_x86] at valid ⊢
  exact inside_offset valid fit positive

theorem stack_mem {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {off width : Nat} (fit : off + width ≤ 56) (positive : 0 < width)
    (i : Nat) (hi : i < width) :
    (p.stackRead os.profile).Contains (frame p + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  offset_in geo.stackValid (stack_inside geo fit positive) hi

theorem state_inside {p : Buffers} (valid : p.stateRegion.Valid)
    {off width : Nat} (fit : off + width ≤ p.extent) (positive : 0 < width) :
    inside p.stateRegion (p.state + BitVec.ofNat 64 off) width :=
  inside_offset valid fit positive

theorem write_is_readable_stack (os : OS) (p : Buffers) (v : Address)
    (write : (p.stackWrite os.profile).Contains v) : (p.stackRead os.profile).Contains v := by
  rw [stackRead_x86]
  rw [stackWrite_x86] at write
  rcases write with ⟨low, high⟩
  exact ⟨low, Nat.lt_of_lt_of_le high (Nat.add_le_add_left (by decide : 48 ≤ 56) _)⟩

theorem writable_stack_mem {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {off width : Nat} (fit : off + width ≤ 48) (positive : 0 < width)
    (i : Nat) (hi : i < width) :
    (p.stackWrite os.profile).Contains (frame p + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  have read := geo.stackValid
  rw [stackRead_x86] at read
  rw [stackWrite_x86]
  have valid : (⟨frame p, 48⟩ : Region).Valid := by
    change (frame p).toNat + 48 ≤ 2^64
    change (frame p).toNat + 56 ≤ 2^64 at read
    omega
  exact offset_in valid (inside_offset valid fit positive) hi

theorem stack_store {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Mem) (off : Nat) (fit : off + 8 ≤ 48) (value : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m
      (m.writeSize .q (frame p + BitVec.ofNat 64 off) value) :=
  MemoryFrame.word _ _ _ (writable_stack_mem geo fit (by decide))

theorem stack_keep {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Mem) (rd wr : Nat) (readFits : rd + 8 ≤ 56) (writeFits : wr + 8 ≤ 48)
    (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) (value : Address) :
    (m.writeSize .q (frame p + BitVec.ofNat 64 wr) value).readSize .q (frame p + BitVec.ofNat 64 rd) =
      m.readSize .q (frame p + BitVec.ofNat 64 rd) := by
  let a := frame p + BitVec.ofNat 64 wr
  have changed : MemoryFrame (fun q => ∃ k < 8, q = a + BitVec.ofNat 64 k) m
      (m.writeSize .q a value) := MemoryFrame.word _ _ _ (fun i hi => ⟨i, hi, rfl⟩)
  apply changed.read64
  intro i hi ⟨j, hj, eq⟩
  have valid := geo.stackValid
  rw [stackRead_x86] at valid
  simp only [a, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have rNat := offset_nat valid (d := rd + i) (w := 1) (by change rd + i + 1 ≤ 56; omega) (by decide)
  have wNat := offset_nat valid (d := wr + j) (w := 1) (by change wr + j + 1 ≤ 56; omega) (by decide)
  change (frame p + BitVec.ofNat 64 (rd+i)).toNat = (frame p).toNat + (rd+i) at rNat
  change (frame p + BitVec.ofNat 64 (wr+j)).toNat = (frame p).toNat + (wr+j) at wNat
  rw [eq, wNat] at rNat
  omega


set_option maxHeartbeats 800000 in
theorem stack_written {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Mem) (off : Nat) (fit : off + 8 ≤ 48) (value : Address) :
    (m.writeSize .q (frame p + BitVec.ofNat 64 off) value).readSize .q
      (frame p + BitVec.ofNat 64 off) = value := by
  let a := frame p + BitVec.ofNat 64 off
  have fits := stack_inside geo (off := off) (width := 8) (by omega) (by decide)
  have valid := geo.stackValid
  change (p.stackRead os.profile).base.toNat + (p.stackRead os.profile).size ≤ 2^64 at valid
  have endFit : a.toNat + 8 ≤ 2^64 := by
    have fits_end := fits.2
    change a.toNat + 8 ≤ (p.stackRead os.profile).base.toNat +
      (p.stackRead os.profile).size at fits_end
    omega
  change (m.writeSize .q a value).readSize .q a = value
  apply BitVec.eq_of_toNat_eq
  rw [← Quic.HeapFree.X86_64.le64 _ _ endFit]
  have written (q : Nat) :
      bytes (m.writeSize .q a value) q = (Write.mk a.toNat 8 value.toNat).apply (bytes m) q := by
    have eq := Quic.HeapFree.X86_64.write8_bytes m a.toNat value q endFit
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
    unfold bytes
    rw [eq]
    unfold Write.apply
    split
    · rename_i fit
      have digit := Quic.HeapFree.X86_64.toLE_shift 8 value (q-a.toNat) (by omega)
      exact digit.symm
    · rfl
  have eq := StreamDrop.readLE_agree (base := a.toNat) (other := a.toNat) (width := 8)
    (fun i _ => written (a.toNat+i))
  rw [eq, StreamDrop.read_write_eq]
  exact Nat.mod_eq_of_lt value.isLt

end Quic.StreamAdvance.X86_64

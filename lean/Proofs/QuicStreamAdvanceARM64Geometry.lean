import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicHeapAllocARM64Bytes

namespace Quic.StreamAdvance.ARM64

open Arm64 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open Quic.HeapFree.Registered (inside returnPC)
open Quic.Put24.Contract (Load)

def frame (p : Buffers) : Address := p.sp - 48

theorem stackWrite_arm (os : OS) (p : Buffers) : p.stackWrite os.profile = ⟨frame p, 48⟩ := by
  cases os <;> rfl

theorem stackRead_arm (os : OS) (p : Buffers) : p.stackRead os.profile = ⟨frame p, 48⟩ := by
  cases os <;> rfl

theorem stackWritable_arm (os : OS) : stackWritable os.profile = 48 := by cases os <;> rfl

theorem frame_nat {os : OS} {p : Buffers} (geo : Geometry os.profile p) :
    (frame p).toNat = p.sp.toNat - 48 := by
  have n := geo.stackNonWrapping
  rw [stackWritable_arm] at n
  unfold frame
  rw [BitVec.toNat_sub_of_le n]
  rfl

theorem frame_mod {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (aligned : p.sp.toNat % 16 = 0) : (frame p).toNat % 16 = 0 := by
  have n := geo.stackNonWrapping
  rw [stackWritable_arm] at n
  rw [frame_nat geo]
  omega

theorem stack_inside {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {off width : Nat} (fit : off + width ≤ 48) (positive : 0 < width) :
    inside (p.stackRead os.profile) (frame p + BitVec.ofNat 64 off) width := by
  have valid := geo.stackValid
  rw [stackRead_arm] at valid ⊢
  exact inside_offset valid fit positive

theorem stack_mem {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {off width : Nat} (fit : off + width ≤ 48) (positive : 0 < width)
    (i : Nat) (hi : i < width) :
    (p.stackRead os.profile).Contains (frame p + BitVec.ofNat 64 off + BitVec.ofNat 64 i) :=
  offset_in geo.stackValid (stack_inside geo fit positive) hi

theorem state_inside {p : Buffers} (valid : p.stateRegion.Valid)
    {off width : Nat} (fit : off + width ≤ p.extent) (positive : 0 < width) :
    inside p.stateRegion (p.state + BitVec.ofNat 64 off) width :=
  inside_offset valid fit positive

theorem stack_store {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Memory) (off : Nat) (fit : off + 8 ≤ 48) (value : Address) :
    MemoryFrame (p.stackRead os.profile).Contains m
      (m.write64 (frame p + BitVec.ofNat 64 off) value) :=
  MemoryFrame.word _ _ _ (stack_mem geo fit (by decide))

theorem stack_keep {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Memory) (rd wr : Nat) (readFits : rd + 8 ≤ 48) (writeFits : wr + 8 ≤ 48)
    (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) (value : Address) :
    (m.write64 (frame p + BitVec.ofNat 64 wr) value).read64 (frame p + BitVec.ofNat 64 rd) =
      m.read64 (frame p + BitVec.ofNat 64 rd) := by
  let a := frame p + BitVec.ofNat 64 wr
  have changed : MemoryFrame (fun q => ∃ k < 8, q = a + BitVec.ofNat 64 k) m
      (m.write64 a value) := MemoryFrame.word _ _ _ (fun i hi => ⟨i, hi, rfl⟩)
  apply changed.read64
  intro i hi ⟨j, hj, eq⟩
  have valid := geo.stackValid
  rw [stackRead_arm] at valid
  simp only [a, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have rNat := offset_nat valid (d := rd + i) (w := 1) (by change rd + i + 1 ≤ 48; omega) (by decide)
  have wNat := offset_nat valid (d := wr + j) (w := 1) (by change wr + j + 1 ≤ 48; omega) (by decide)
  change (frame p + BitVec.ofNat 64 (rd+i)).toNat = (frame p).toNat + (rd+i) at rNat
  change (frame p + BitVec.ofNat 64 (wr+j)).toNat = (frame p).toNat + (wr+j) at wNat
  rw [eq, wNat] at rNat
  omega

theorem stack_written {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Memory) (off : Nat) (fit : off + 8 ≤ 48) (value : Address) :
    (m.write64 (frame p + BitVec.ofNat 64 off) value).read64 (frame p + BitVec.ofNat 64 off) = value := by
  have fits := stack_inside geo fit (by decide : 0 < 8)
  have valid := geo.stackValid
  change (p.stackRead os.profile).base.toNat + (p.stackRead os.profile).size ≤ 2^64 at valid
  have endFit : (frame p + BitVec.ofNat 64 off).toNat + 8 ≤ 2^64 := by unfold inside at fits; omega
  let a := frame p + BitVec.ofNat 64 off
  let buf : Quic.HeapAlloc.Registered.Buffers := ⟨0, a, 0, 0, 0, 0, 8⟩
  have written := Quic.HeapAlloc.ARM64.state_write64_word (p := buf) m 0 value.toNat
    endFit (by change 0 + 8 ≤ 8; decide) value.isLt
  change Quic.HeapAlloc.ARM64.bytes (m.write64 (a + 0) (BitVec.ofNat 64 value.toNat)) =
    (Quic.HeapAlloc.Write.mk (a.toNat + 0) 8 value.toNat).apply
      (Quic.HeapAlloc.ARM64.bytes m) at written
  have ofNat : BitVec.ofNat 64 value.toNat = value := by simp
  have zero : a + (0 : Address) = a := by exact BitVec.add_zero a
  rw [zero, ofNat, Nat.add_zero] at written
  change (m.write64 a value).read64 a = value
  apply BitVec.eq_of_toNat_eq
  rw [← Quic.HeapAlloc.ARM64.le64 _ _ endFit, written, StreamDrop.read_write_eq]
  exact Nat.mod_eq_of_lt value.isLt

theorem actual_release {os : OS} {load : Load os.profile} {a : Invocation os}
    (entry : Loaded load a) :
    a.callee.actualCall = load.actualEntry + 156 ∧
    a.callee.actualEntry = load.actualEntry + 156 + (-48156) ∧
    returnPC a.callee = load.actualEntry + 160 := by
  obtain ⟨linked, _⟩ := entry.incoming
  obtain ⟨heap, site, slide⟩ := entry.link
  have same := load.entryIdentity
  have nested := a.callee.entryIdentity
  have call := a.callee.callIdentity
  unfold returnPC
  rw [call, nested, heap, site, slide, same, linked]
  cases os <;> (simp only [OS.profile, Quic.StreamDropRx.ARM64.OS.profile, linkMap, Quic.Put24.Contract.Profile.callLength]; bv_omega)

end Quic.StreamAdvance.ARM64

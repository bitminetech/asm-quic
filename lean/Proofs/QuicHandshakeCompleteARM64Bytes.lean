import Proofs.QuicHeapAllocARM64Bytes
import Proofs.QuicHandshakeCompleteARM64Ops
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.HeapAlloc (Write readLE)

def frame (p : Buffers) := p.sp - 112
def slot (p : Buffers) (d : Nat) := frame p + BitVec.ofNat 64 d
def ptr (p : Buffers) (d : Nat) := p.state + BitVec.ofNat 64 d

theorem stack_keep {os : OS} {p : Buffers} (_geo : Geometry os.profile p)
    (m : Memory) (rd wr : Nat) (readFits : rd + 8 ≤ 112) (writeFits : wr + 8 ≤ 112)
    (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) (value : Address) :
    (m.write64 (frame p + BitVec.ofNat 64 wr) value).read64 (frame p + BitVec.ofNat 64 rd) =
      m.read64 (frame p + BitVec.ofNat 64 rd) := by
  let a := frame p + BitVec.ofNat 64 wr
  have changed : MemoryFrame (fun q => ∃ k < 8, q = a + BitVec.ofNat 64 k) m
      (m.write64 a value) := MemoryFrame.word _ _ _ (fun i hi => ⟨i, hi, rfl⟩)
  apply changed.read64
  intro i hi ⟨j, hj, eq⟩
  simp only [a, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have same := congrArg (fun x => (x - frame p).toNat) eq
  simp only [BitVec.add_comm (frame p), BitVec.add_sub_cancel, BitVec.toNat_ofNat] at same
  omega

theorem stack_written {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Memory) (off : Nat) (fit : off + 8 ≤ 112) (value : Address) :
    (m.write64 (frame p + BitVec.ofNat 64 off) value).read64 (frame p + BitVec.ofNat 64 off) = value := by
  have wr := geo.stack_read (stack_room geo off 8 fit (by decide))
  have endFit : (frame p + BitVec.ofNat 64 off).toNat + 8 ≤ 2^64 :=
    Nat.le_trans wr.2 geo.stackValid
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

end Quic.HandshakeComplete.Machine.ARM64

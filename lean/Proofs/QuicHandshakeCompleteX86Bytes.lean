import Proofs.QuicHandshakeCompleteX86Ops
import Proofs.QuicHandshakeCompleteGeometry

namespace Quic.HandshakeComplete.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapAlloc (Write readLE)

def frame (p : Buffers) := p.sp - 56
def slot (p : Buffers) (d : Nat) := frame p + BitVec.ofNat 64 d
def ptr (p : Buffers) (d : Nat) := p.state + BitVec.ofNat 64 d

theorem stack_keep {os : OS} {p : Buffers} (_geo : Geometry os.profile p)
    (m : Mem) (rd wr : Nat) (readFits : rd + 8 ≤ 64) (writeFits : wr + 8 ≤ 56)
    (apart : rd + 8 ≤ wr ∨ wr + 8 ≤ rd) (value : Address) :
    (m.writeSize .q (frame p + BitVec.ofNat 64 wr) value).readSize .q (frame p + BitVec.ofNat 64 rd) =
      m.readSize .q (frame p + BitVec.ofNat 64 rd) := by
  let a := frame p + BitVec.ofNat 64 wr
  have changed : MemoryFrame (fun q => ∃ k < 8, q = a + BitVec.ofNat 64 k) m
      (m.writeSize .q a value) := MemoryFrame.word _ _ _ (fun i hi => ⟨i, hi, rfl⟩)
  apply changed.read64
  intro i hi ⟨j, hj, eq⟩
  simp only [a, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have same := congrArg (fun x => (x - frame p).toNat) eq
  simp only [BitVec.add_comm (frame p), BitVec.add_sub_cancel, BitVec.toNat_ofNat] at same
  omega

theorem stack_written {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    (m : Mem) (off : Nat) (fit : off + 8 ≤ 56) (value : Address) :
    (m.writeSize .q (frame p + BitVec.ofNat 64 off) value).readSize .q
      (frame p + BitVec.ofNat 64 off) = value := by
  let a := frame p + BitVec.ofNat 64 off
  have wr := geo.stack_read (stack_room geo off 8 fit (by decide))
  have endFit : (frame p + BitVec.ofNat 64 off).toNat + 8 ≤ 2^64 :=
    Nat.le_trans wr.2 geo.stackValid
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

end Quic.HandshakeComplete.Machine.X86_64

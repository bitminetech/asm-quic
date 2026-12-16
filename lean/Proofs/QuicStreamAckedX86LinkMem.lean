import Proofs.QuicStreamAckedX86Extra
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

def pushed (p : Buffers) (m : Mem) (v : Address) :=
  m.writeSize .q (frame p - 8) v

theorem pushed_frame (g : Geometry os.profile p) (m : Mem) (v : Address) :
    MemoryFrame (p.stackWrite os.profile).Contains m (pushed p m v) :=
  MemoryFrame.word _ _ _ fun _ hi =>
    offset_in (r := p.stackWrite os.profile)
      (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) g.stackValid)
      (child_scope g) hi

theorem pushed_link (g : Geometry os.profile p) (m : Mem) (v : Address) :
    (pushed p m v).readSize .q (frame p-8) = v := by
  let a := frame p-8
  let value := v
  have endFit : a.toNat + 8 ≤ 2^64 := Nat.le_trans (g.stack_read (child_scope g)).2 g.stackValid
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
    (fun i _ => written (a.toNat + i))
  rw [eq, StreamDrop.read_write_eq]
  exact Nat.mod_eq_of_lt value.isLt

theorem pushed_keep (p : Buffers) (m : Mem) (v : Address) {i : Nat} (fit : i+8 ≤ 80) :
    (pushed p m v).readSize .q (slot p i) = m.readSize .q (slot p i) := by
  let a := frame p - 8
  have w : MemoryFrame (fun q => ∃ j < 8, q = a + BitVec.ofNat 64 j) m (pushed p m v) :=
    MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  apply w.read64
  intro j hj
  rintro ⟨k,hk,bad⟩
  have eq : BitVec.ofNat 64 i + BitVec.ofNat 64 j =
      -(8 : Address) + BitVec.ofNat 64 k := by
    unfold slot a at bad
    bv_omega
  have sum : BitVec.ofNat 64 (i + j + 8) = BitVec.ofNat 64 k := by
    rw [BitVec.ofNat_add,BitVec.ofNat_add,eq]
    bv_omega
  have ord := congrArg BitVec.toNat sum
  simp only [BitVec.toNat_ofNat] at ord
  omega

theorem Saved.push {m : Mem} {v : Address} (h : Saved p s v m) (w : Address) :
    Saved p s v (pushed p m w) := h.transport fun _ hi => pushed_keep p m w hi.1

theorem Packed.push {m : Mem} {v : Address} {r : Interval} (h : Packed p m r v) (w : Address) :
    Packed p (pushed p m w) r v :=
  ⟨(pushed_keep p m w (i := 0) (by decide)).trans h.start,
   (pushed_keep p m w (i := 8) (by decide)).trans h.stop,
   (pushed_keep p m w (i := 16) (by decide)).trans h.last⟩

theorem Packed.stateWrite {m u : Mem} {r : Interval} {v : Address}
    (h : Packed p m r v) (g : Geometry os.profile p) (w : MemoryFrame p.ram.Contains m u) :
    Packed p u r v := by
  have same (i : Nat) (fit : i+8 ≤ 72) : u.readSize .q (slot p i) = m.readSize .q (slot p i) := by
    apply w.read64
    intro j hj hit
    apply g.stateApart _ hit
    exact offset_in g.stackValid (g.stack_read (frameScope g i 8 fit (by decide))) hj
  exact ⟨(same 0 (by decide)).trans h.start,(same 8 (by decide)).trans h.stop,
    (same 16 (by decide)).trans h.last⟩

theorem wrapper_bytes (e : Loaded l a)
    {m : Mem} (w : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem m) :
    ∀ i (hi : i < (image os.profile).length),
      bytes m ((buffers a).entry.toNat + i) = (image os.profile)[i] := by
  intro i hi
  have g := e.geometry
  let p := buffers a
  let v := p.entry + BitVec.ofNat 64 i
  have fit : i + 1 ≤ (p.code os.profile).size := hi
  have eq : v.toNat = p.entry.toNat + i := offset_nat g.codeValid fit (by decide : 0 < 1)
  have area : (p.code os.profile).Contains v := by
    change p.entry.toNat ≤ v.toNat ∧ v.toNat < p.entry.toNat + (image os.profile).length
    omega
  have orig : readsImage a.initial.mem.read p.entry (image os.profile) := by
    have same : image os.profile = x86Image := by cases os <;> rfl
    rw [same]; simpa only [p,buffers,e.caller] using e.wrapperImage
  have byte := orig i hi
  change bytes m (p.entry.toNat + i) = _
  rw [← eq,bytes_address,w _ (g.protect_code area)]
  exact UInt8.toBitVec_inj.mp byte

end Quic.StreamAcked.X86_64

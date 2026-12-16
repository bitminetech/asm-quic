import Proofs.QuicRefLostX86Call
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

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


def findSetup (p : Buffers) : Event :=
  ⟨addr p.entry 198,3,[]⟩

structure FindReady (a : Invocation os) (s : Cpu) : Prop extends Gate a s where
  pc : AtSite a s (callOffset .find)
  out : s.regs.rdx = (buffers a).arg os.profile

theorem find_ready (e : Loaded l a) (targets : Targets (buffers a)) (h : Gate a s)
    {mask : Address} (bits : s.regs.r13 = mask) (pc : AtSite a s 198) :
    ∃ t, Steps (buffers a).entry [findSetup (buffers a)] s t ∧ FindReady a t ∧ t.regs.r13 = mask := by
  let p := buffers a
  let t := scalar p.entry s 198
  have step := scalarStep (s := s) 198 (by decide) (h.image e) pc h.running (canonical_code e)
    targets.space targets.lookup targets.stream
    (by intro bad; exact False.elim ((by decide : (198 : Nat) ≠ 294) bad)) (.stop t)
  refine ⟨t,step,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,rfl,?_⟩,bits⟩
  change s.regs.rsp = _
  rw [h.sp]
  cases os <;> exact (BitVec.add_zero _).symm

end Quic.RefLost.X86_64

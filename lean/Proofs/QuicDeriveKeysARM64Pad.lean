import Proofs.QuicDeriveKeysARM64Setup
namespace Quic.DeriveKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Part} {done : List UInt8}

open Quic.MessageHash.ARM64 (writable)
open Quic.ExpandLabel (collect collect_size)

private theorem read8_write8_same (m : Memory) (p : Address) (v : BitVec 8) :
    (m.write8 p v).read8 p = v := by
  simp [Memory.read8, Memory.write8]

private theorem read8_write8_other (m : Memory) (p q : Address) (v : BitVec 8) (out : q ≠ p) :
    (m.write8 p v).read8 q = m.read8 q := by
  simp [Memory.read8, Memory.write8, out]

private theorem read8_write32_same (m : Memory) (p : Address) (v : BitVec 32) (k : Nat) (lt : k < 4) :
    (m.write32 p v).read8 (p + BitVec.ofNat 64 k) = v.extractLsb' (8*k) 8 := by
  have different (i j : Address) (h : i ≠ j) : p + i ≠ p + j := by
    intro eq
    apply h
    bv_omega
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cases with h | h | h | h <;> subst k <;>
    simp [Memory.write32, read8_write8_same, read8_write8_other, different]

theorem zeros (m : Memory) (a : Address) :
    collect (m.write32 a 0).read8 a 4 = [0,0,0,0] := by
  have byte (i : Nat) (hi : i < 4) :
      UInt8.ofBitVec ((m.write32 a 0).read8 (atByte a i)) = 0 := by
    rw [atByte,read8_write32_same _ _ _ _ hi]
    simp
  change [UInt8.ofBitVec ((m.write32 a 0).read8 (atByte a 0)),
    UInt8.ofBitVec ((m.write32 a 0).read8 (atByte a 1)),
    UInt8.ofBitVec ((m.write32 a 0).read8 (atByte a 2)),
    UInt8.ofBitVec ((m.write32 a 0).read8 (atByte a 3))] = _
  rw [byte 0 (by decide),byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

theorem padAway (m : Memory) (p : Address) (out : ∀ i < 4, a ≠ p + BitVec.ofNat 64 i) :
    (m.write32 p 0).cells a = m.cells a := by
  have h0 : a ≠ p := by simpa using out 0 (by decide)
  have h1 := out 1 (by decide)
  have h2 := out 2 (by decide)
  have h3 := out 3 (by decide)
  simp [Memory.write32,Memory.write8,h0,h1,h2,h3]

def padLog (base dst : Address) : List Event := [⟨base+100,4,[(.write,dst+28,4)]⟩]

theorem padPath (e : Entry base s) (h : Returned base s t .iv done) (len : done.length = 28) :
    Path base t (padLog base (reg s 1)) (op25 t) ∧
    Resident base s (op25 t) (done ++ [0,0,0,0]) ∧ Held s (op25 t) ∧ (op25 t).pc = base+104 := by
  have grant : t.mem.canWrite (reg t 20 + 28) 4 = true := by
    rw [h.dst,writable h.keep]
    exact e.pad
  have pc : t.pc = base+100 := h.pc
  have step := one (k:=25) (s:=t) (h.image e) (by decide) pc h.live dec25 (op25_eq _ _ grant)
  change Path base t (padLog base (reg t 20)) (op25 t) at step
  rw [h.dst] at step
  have keep := h.keep.trans step.keeps
  have away (x : Address) (far : ¬within (reg s 1) 48 x) : (op25 t).mem.cells x = t.mem.cells x := by
    simp only [op25,h.dst]
    apply padAway
    rintro i hi rfl
    apply far
    change within (reg s 1) 48 (atByte (atByte (reg s 1) 28) i)
    rw [Quic.HkdfExtract.plus]
    exact Quic.HkdfExtract.inside e.inputs.output.bound (show 28+i < 48 by omega)
  have pad : Padded (pointers base s) t.mem.read8 (op25 t).mem.read8 := by
    simp only [Padded,pointers,op25,h.dst]
    refine ⟨zeros _ _,?_⟩
    intro a ha
    have fit : (reg s 1).toNat + 48 ≤ 2^64 := e.inputs.output.bound
    have bound : (atByte (reg s 1) 28).toNat + 4 ≤ 2^64 := by
      rw [pos fit (by decide)]
      omega
    have same := padAway (a:=a) t.mem (atByte (reg s 1) 28)
      (fun i hi eq => ha (eq.symm ▸ Quic.HkdfExtract.inside bound hi))
    change (t.mem.write32 (atByte (reg s 1) 28) 0).read8 a = _
    simp only [Memory.read8,same]
  refine ⟨step,⟨h.sp,h.live,keep,?_,fun x hx => (away x hx.2).trans (h.cells x hx),
    h.progress.pad e.inputs len pad⟩,⟨h.src,h.dst⟩,?_⟩
  · intro i hi
    apply Eq.trans _ (h.slots i hi)
    apply away
    exact fun bad => e.inputs.output.apart _ bad (by
      unfold within
      rw [slotNat e hi,bottomNat e]
      have := e.room
      omega)
  · change t.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl

end Quic.DeriveKeys.ARM64

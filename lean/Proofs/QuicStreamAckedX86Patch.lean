import Proofs.QuicStreamAckedX86Store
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

private theorem read_written_byte (m : Mem) (base value : Address) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [Quic.HeapAlloc.X86_64.writeN_other, Mem.read_write_same]
      intro j hj same
      have bad : 0#64 = BitVec.ofNat 64 (1 + j) := by
        have shifted : base = base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]
          exact same
        rw [← BitVec.ofNat_add] at shifted
        exact (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_zero] using shifted)
      have natEq := congrArg BitVec.toNat bad
      change 0 = (1 + j) % 2 ^ 64 at natEq
      rw [Nat.mod_eq_of_lt (show 1 + j < 2 ^ 64 by omega)] at natEq
      omega
    | succ i =>
      have addr : base + BitVec.ofNat 64 (i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        ac_rfl
      unfold Mem.writeN
      rw [addr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

def digit (w : Address) (i : Nat) := (w >>> (8*i)).setWidth 8

theorem read_digit (m : Mem) (p : Address) (i : Nat) (hi : i < 8) :
    digit (m.readSize .q p) i = m.read (p + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [digit,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight]
  simp only [hj,decide_true,Bool.true_and]
  exact readN_bit m p 8 i j hi hj (by omega)

theorem or_digit (a b : Address) (i : Nat) :
    digit (a ||| b) i = digit a i ||| digit b i := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [digit, BitVec.getLsbD_or,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
    hj,decide_true,Bool.true_and]

def patchByte (m : Mem) (p b : Address) :=
  m.writeSize .b p ((m.readSize .b p ||| b) &&& 255)

theorem patch_eq (m : Mem) (p b : Address) :
    (patchByte m p b).read p = m.read p ||| b.setWidth 8 := by
  have read : m.readSize .b p = (m.read p).setWidth 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  unfold patchByte
  rw [read]
  change (m.write p _).read p = _
  rw [Mem.read_write_same]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have high : (255 : Address).getLsbD j = true := by
    have bits : ∀ k : Fin 8, (255 : Address).getLsbD k.val = true := by decide +kernel
    exact bits ⟨j,hj⟩
  simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_and,BitVec.getLsbD_or,hj,
    show j < 64 by omega,high,decide_true,Bool.and_true,Bool.true_and]

theorem patch_or (m : Mem) (p mask b : Address) (k : Nat) (hk : k < 8)
    (bits : ∀ j : Fin 8, digit mask j.val = if j.val = k then b.setWidth 8 else 0) :
    ∀ q, (patchByte m (p + BitVec.ofNat 64 k) b).read q =
      (m.writeSize .q p (m.readSize .q p ||| mask)).read q := by
  intro q
  by_cases hit : ∃ i < 8, q = p + BitVec.ofNat 64 i
  · obtain ⟨i,hi,rfl⟩ := hit
    rw [show (m.writeSize .q p (m.readSize .q p ||| mask)).read (p + BitVec.ofNat 64 i) =
      digit (m.readSize .q p ||| mask) i from read_written_byte _ _ _ 8 i hi (by decide),
      or_digit,read_digit _ _ _ hi]
    have h : digit mask i = if i = k then b.setWidth 8 else 0 := bits ⟨i,hi⟩
    rw [h]
    by_cases eq : i = k
    · subst i; rw [if_pos rfl,patch_eq]
    have apart : p + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 k := by
      intro same
      have nat := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
      rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at nat
      contradiction
    rw [if_neg eq]
    change (m.write (p + BitVec.ofNat 64 k) _).read _ = _
    rw [Mem.read_write_ne _ _ _ _ apart]
    simp
  · have away : ∀ i < 8, q ≠ p + BitVec.ofNat 64 i := fun i hi eq => hit ⟨i,hi,eq⟩
    change (m.write (p + BitVec.ofNat 64 k) _).read q = (m.writeN _ _ 8).read q
    rw [Mem.read_write_ne _ _ _ _ (away k hk),Quic.HeapAlloc.X86_64.writeN_other _ _ _ _ _ away]

theorem patch_field (e : Loaded l a) (m : Mem) (d : Nat) (fit : d+8 ≤ 352)
    (mask b : Address) (k : Nat) (hk : k < 8)
    (bits : ∀ j : Fin 8, digit mask j.val = if j.val = k then b.setWidth 8 else 0) :
    let p := buffers a
    let x := streamPtr a + BitVec.ofNat 64 d
    let u := patchByte m (x + BitVec.ofNat 64 k) b
    MemoryFrame p.ram.Contains m u ∧
      stateBytes (bytes u) p = (Write.mk ((input a).stream+d) 8
        (m.readSize .q x ||| mask).toNat).apply (stateBytes (bytes m) p) := by
  let x := streamPtr a + BitVec.ofNat 64 d
  let v := m.readSize .q x ||| mask
  obtain ⟨w,view⟩ := write_field e m d fit v
  have agree : (patchByte m (x + BitVec.ofNat 64 k) b).read = (m.writeSize .q x v).read :=
    funext (patch_or m x mask b k hk bits)
  constructor
  · intro q outside
    rw [agree]; exact w q outside
  · have same : bytes (patchByte m (x + BitVec.ofNat 64 k) b) = bytes (m.writeSize .q x v) := by
      funext i
      unfold bytes Quic.HeapFree.X86_64.bytes
      rw [agree]
    rw [same]; exact view

end Quic.StreamAcked.X86_64

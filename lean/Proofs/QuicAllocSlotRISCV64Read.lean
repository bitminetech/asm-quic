import Proofs.QuicAllocSlotRISCV64Step
import Proofs.QuicAllocSlotBounds

noncomputable section
namespace Quic.AllocSlot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)

theorem mapping_eq (a : Invocation) {s t : RAMMachine} (eq : s.mem = t.mem) :
    mapping a s = mapping a t := by
  unfold mapping read
  rw [eq]

private theorem readLE_succ (mem : Bytes) (a n : Nat) :
    readLE mem a (n+1) = (mem a).toNat + 256 * readLE mem (a+1) n := by
  simp only [readLE, EthLib.Base.ByteOrder.ofLE, ← Array.foldr_toList, Vector.ofFn,
    Array.toList_ofFn, List.ofFn_succ, List.foldr_cons, Fin.val_zero, Fin.val_succ, Nat.add_zero]
  have h : (fun (j : Fin n) => mem (a + (j.val+1))) = (fun j => mem (a+1+j.val)) := by
    funext j
    congr 1
    omega
  rw [h]

theorem readLE_mapped (a : Invocation) (s : RAMMachine) (p : Address) (n : Nat)
    (valid : p.toNat+n ≤ 2^64) :
    readLE (bytes a s) p.toNat n = (mappedBytes (mapping a s) p n).toNat := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have byte : (bytes a s p.toNat).toNat = (read a s p).toNat := by
      unfold bytes
      rw [if_pos p.isLt, BitVec.ofNat_toNat]
      rfl
    cases n with
    | zero =>
      rw [readLE_succ, byte]
      rfl
    | succ n =>
      have addr : (p+1#64).toNat = p.toNat+1 := toNat_offset p 1 (by omega)
      have tail := ih (p+1#64) (by rw [addr]; omega)
      rw [readLE_succ, byte, ← addr, tail]
      simp only [mappedBytes, BitVec.toNat_append]
      have low : (mapping a s).byteAt p = read a s p := rfl
      rw [low, ← Nat.shiftLeft_add_eq_or_of_lt (read a s p).isLt, Nat.shiftLeft_eq]
      change (read a s p).toNat + 256 * _ = _ * 2^8 + (read a s p).toNat
      omega

theorem word_value {s : RAMMachine} {v : Address} {n : Nat}
    (h : HasWord s n v) (valid : n = 1 ∨ n = 5 ∨ n = 6 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13) :
    @reg s (xreg n) (cast (by rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
      (inferInstance : Inhabited Address)) = word n v := by
  have nz : n ≠ 0 := by rcases valid with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold reg
  rw [word_seen h nz]
  rfl

theorem table_aligned {p : Public} (lease : Leases p imageBytes.length 0) (i k : Nat)
    (mod8 : k % 8 = 0) :
    (p.table + BitVec.ofNat 64 (i*p.stride+k)).toNat % 8 = 0 := by
  have table := lease.aligned p.table (by simp)
  obtain stride | stride := lease.stride <;>
    simp only [stride, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem table_aligned4 {p : Public} (lease : Leases p imageBytes.length 0) (i k : Nat)
    (mod4 : k % 4 = 0) :
    (p.table + BitVec.ofNat 64 (i*p.stride+k)).toNat % 4 = 0 := by
  have table := lease.aligned p.table (by simp)
  obtain stride | stride := lease.stride <;>
    simp only [stride, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem slotAddress_add (p : Public) (i k : Nat) :
    p.table + BitVec.ofNat 64 (i*p.stride) + BitVec.ofNat 64 k =
      p.table + BitVec.ofNat 64 (i*p.stride+k) := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem slot_read_nat (a : Invocation) (s : RAMMachine) (p : Public)
    (lease : Leases p imageBytes.length 0) (i k w : Nat) (hi : i < p.count)
    (within : k+w ≤ p.stride) (nonzero : 0 < w) :
    let slot := p.table + BitVec.ofNat 64 (i*p.stride)
    readLE (tableBytes (bytes a s) p.table.toNat) (i*p.stride+k) w =
      (mappedBytes (mapping a s) (slot+BitVec.ofNat 64 k) w).toNat := by
  have valid := lease.valid p.tableRegion (by simp)
  have extent := slotExtent hi within
  have inside : RegionFits p.tableRegion (p.table+BitVec.ofNat 64 (i*p.stride+k)) w :=
    fitsOffset valid extent nonzero
  have address := toNat_offset p.table (i*p.stride+k) (by
    change p.table.toNat+p.tableRegion.size ≤ 2^64 at valid
    omega)
  dsimp only
  rw [slotAddress_add, ← readLE_mapped _ _ _ _ (Nat.le_trans inside.2 valid), address]
  simp only [readLE, tableBytes, Nat.add_assoc]

end Quic.AllocSlot.RISCV64

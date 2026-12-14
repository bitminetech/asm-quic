import Proofs.QuicHeapAllocRISCV64Step
import Proofs.QuicHeapAllocRegion

noncomputable section
namespace Quic.HeapAlloc.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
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
      have addr : (p+1#64).toNat = p.toNat+1 := by
        rw [BitVec.toNat_add]
        change (p.toNat + 1) % 2^64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have tail := ih (p+1#64) (by rw [addr]; omega)
      rw [readLE_succ, byte, ← addr, tail]
      simp only [mappedBytes, BitVec.toNat_append]
      have low : (mapping a s).byteAt p = read a s p := rfl
      rw [low, ← Nat.shiftLeft_add_eq_or_of_lt (read a s p).isLt, Nat.shiftLeft_eq]
      change (read a s p).toNat + 256 * _ = _ * 2^8 + (read a s p).toNat
      omega

theorem bytes_mem_congr {a : Invocation} {s t : RAMMachine} (h : s.mem = t.mem) :
    bytes a s = bytes a t := by
  funext q
  simp only [bytes, read, h]

private theorem patch_byte (s : RAMMachine) (v : Address) (w : Nat) (data : BitVec (8 * w))
    (small : w ≤ 8) (i : Nat) (hi : i < w) :
    (patch s v w data).mem[(v + BitVec.ofNat 64 i).toNat]? =
      some ((data >>> (8 * i)).setWidth 8) := by
  let step := fun m j => patchRAM m (v + BitVec.ofNat 64 j) ((data >>> (8 * j)).setWidth 8)
  let q := (v + BitVec.ofNat 64 i).toNat
  have apart (j : Nat) (hj : j < w) (neq : i ≠ j) : q ≠ (v + BitVec.ofNat 64 j).toNat := by
    intro eq
    unfold q at eq
    have jl : j < 2^64 := by omega
    have il : i < 2^64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt jl, Nat.mod_eq_of_lt il] at eq
    have bound := v.isLt
    omega
  have keep (xs : List Nat) (m : RAMMachine) (h : ∀ j ∈ xs, j < w ∧ i ≠ j) :
      (xs.foldl step m).mem[q]? = m.mem[q]? := by
    induction xs generalizing m with
    | nil => rfl
    | cons j xs ih =>
      rw [List.foldl_cons, ih _ (fun k hk => h k (List.mem_cons_of_mem j hk))]
      obtain ⟨lim, ne⟩ := h j (by simp)
      exact patchRAM_outside _ _ _ _ (apart j lim ne)
  have loop (xs : List Nat) (m : RAMMachine) (nd : xs.Nodup)
      (h : ∀ j ∈ xs, j < w) (hit : i ∈ xs) :
      (xs.foldl step m).mem[q]? = some ((data >>> (8 * i)).setWidth 8) := by
    induction xs generalizing m with
    | nil => simp at hit
    | cons j xs ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hit with rfl | tail
      · rw [keep _ _ (fun k hk => ⟨h k (List.mem_cons_of_mem i hk), fun eq =>
            (List.nodup_cons.mp nd).1 (eq ▸ hk)⟩)]
        exact patchRAM_at _ _ _
      · exact ih _ (List.nodup_cons.mp nd).2 (fun k hk => h k (List.mem_cons_of_mem j hk)) tail
  exact loop _ _ List.nodup_range (fun j hj => List.mem_range.mp hj) (List.mem_range.mpr hi)

theorem patch_bytes {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a)
    (s : RAMMachine) (base w : Nat) (small : w ≤ 8)
    (data : BitVec (8 * w)) (fit : base + w ≤ 2^64)
    (access : siteWrite (buffers load.actualEntry a) (BitVec.ofNat 64 base) w) (q : Nat) :
    bytes a (patch s (a.physical (BitVec.ofNat 64 base)) w data) q =
      if base ≤ q ∧ q < base + w then UInt8.ofBitVec ((data >>> (8 * (q - base))).setWidth 8)
      else bytes a s q := by
  by_cases inStore : base ≤ q ∧ q < base + w
  · rw [if_pos inStore]
    have bound : q < 2^64 := by omega
    have idx : q - base < w := by omega
    have eq : BitVec.ofNat 64 base + BitVec.ofNat 64 (q - base) = BitVec.ofNat 64 q := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le inStore.1]
    unfold bytes read
    rw [if_pos bound, ← eq, e.writeLinear _ _ access _ idx, patch_byte _ _ _ _ small _ idx]
    rfl
  · rw [if_neg inStore]
    unfold bytes read
    by_cases bound : q < 2^64
    · rw [if_pos bound, if_pos bound, patch_outside]
      intro i hi eq
      rw [← e.writeLinear _ _ access _ hi] at eq
      have hit := e.physicalInjective _ _ _ access _ hi (BitVec.eq_of_toNat_eq eq.symm)
      rw [← BitVec.ofNat_add] at hit
      have nat := congrArg BitVec.toNat hit
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + i < 2^64),
        Nat.mod_eq_of_lt bound] at nat
      omega
    · rw [if_neg bound, if_neg bound]

theorem toLE_shift (w bits : Nat) (v : BitVec bits) (j : Nat) (h : j < w) :
    (EthLib.Base.ByteOrder.toLE w v.toNat).getD j 0 =
      UInt8.ofBitVec ((v >>> (8 * j)).setWidth 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]


theorem state_read_nat {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    (s : RAMMachine) (offset w : Nat) (within : offset+w ≤ a.extent) (positive : 0 < w) :
    let p := buffers load.actualEntry a
    readLE (stateBytes (bytes a s) p) offset w =
      (mappedBytes (mapping a s) (p.state + BitVec.ofNat 64 offset) w).toNat := by
  dsimp only
  let p := buffers load.actualEntry a
  have fit := stateFits entry.leases within positive
  have valid := fits_top entry.leases (Or.inl fit)
  have atNat : (p.state + BitVec.ofNat 64 offset).toNat = p.state.toNat + offset :=
    offset_nat (entry.leases.valid (buffers load.actualEntry a).stateRegion (by simp)) within positive
  rw [← readLE_mapped _ _ _ _ valid, atNat]
  simp only [readLE, stateBytes, p, Nat.add_assoc]

theorem store_bytes {a : Invocation} {load : Load .linuxRV} (entry : LoadedEntry load a)
    (s : RAMMachine) (v : Address) (w : Nat) (small : w ≤ 8) (data : BitVec (8*w))
    (scope : siteWrite (buffers load.actualEntry a) v w) :
    bytes a (patch s (a.physical v) w data) = (Write.mk v.toNat w data.toNat).apply (bytes a s) := by
  have valid := fits_top entry.leases (scope.2.imp id Or.inr)
  have address : BitVec.ofNat 64 v.toNat = v := by simp
  funext q
  have patch := patch_bytes entry s v.toNat w small data valid (by rw [address]; exact scope) q
  rw [address] at patch
  rw [patch]
  unfold Write.apply
  split
  · rename_i h
    exact (toLE_shift w _ data (q - v.toNat) (by omega)).symm
  · rfl

end Quic.HeapAlloc.RISCV64

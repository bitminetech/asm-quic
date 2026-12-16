import Proofs.RISCV64ResidentWord
import Proofs.QuicRangesAddRISCV64Step
import Proofs.QuicRangesAddByteOrder
import Proofs.RISCV64StableRAM

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)

theorem stable_put (c : Invocation) {s : RAMMachine} (live : Tracked c s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    Tracked c (put s reg value) := by
  refine ⟨resident_trans live.1 (resident_put c.footprint s reg value scratch),?_⟩
  intro r h
  by_cases eq : r = reg
  · subst r
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ eq]
    exact live.2 _ h

theorem stable_word {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (admitted : Admitted load c) (live : Tracked c s) (i : Nat) (value : Address)
    (within : i+8 ≤ listBytes (bytes c c.state) (layout load c)) :
    Tracked c (patchWord s (c.listPhysical + BitVec.ofNat 64 i) value) := by
  refine ⟨resident_trans live.1 ?_,live.2⟩
  apply resident_patchWord
  intro k hk
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact admitted.listNotProtected _ (by omega)

theorem stable_count {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (admitted : Admitted load c) (live : Tracked c s) (value : BitVec 8) :
    Tracked c (patchRAM s c.listPhysical value) := by
  refine ⟨resident_trans live.1 ?_,live.2⟩
  apply resident_patch
  have nonempty : 0 < listBytes (bytes c c.state) (layout load c) := by
    unfold listBytes RangesRemove.listSize
    dsimp only
    split <;> omega
  simpa using admitted.listNotProtected 0 nonempty

theorem put_bytes (c : Invocation) (s : RAMMachine) (reg : Register) (v : RegisterType reg) :
    bytes c (put s reg v) = bytes c s := rfl

theorem byte_mapping {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (admitted : Admitted load c) (live : Tracked c s) (a : Address) :
    mappedBytes (c.mapping s) a 1 = (bytes c s a.toNat).toBitVec :=
  admitted.coherent s live.1 a

/-- The fetched word projects the live byte memory, including prior writes. -/
theorem word_mapping {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (admitted : Admitted load c) (live : Tracked c s) (a : Address)
    (fits : a.toNat+8 ≤ 2^64) :
    mappedBytes (c.mapping s) a 8 =
      readWord (bytes c s) a.toNat := by
  have address (i : Nat) (hi : i < 8) : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : a.toNat + i < 2^64)]
  have each (i : Nat) (hi : i < 8) :
      (c.mapping s).byteAt (a + BitVec.ofNat 64 i) = (bytes c s (a.toNat + i)).toBitVec := (admitted.coherent s live.1 (a + BitVec.ofNat 64 i)).trans
    (congrArg (fun j => (bytes c s j).toBitVec) (address i hi))
  rw [show mappedBytes (c.mapping s) a 8 =
      (c.mapping s).byteAt (a+7#64) ++ (c.mapping s).byteAt (a+6#64) ++
      (c.mapping s).byteAt (a+5#64) ++ (c.mapping s).byteAt (a+4#64) ++
      (c.mapping s).byteAt (a+3#64) ++ (c.mapping s).byteAt (a+2#64) ++
      (c.mapping s).byteAt (a+1#64) ++ (c.mapping s).byteAt (a+0#64) by
        simp only [mappedBytes, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero]]
  rw [each 7 (by decide), each 6 (by decide), each 5 (by decide), each 4 (by decide),
    each 3 (by decide), each 2 (by decide), each 1 (by decide), each 0 (by decide)]
  simpa [readWord] using (littleEndian64 (fun i => (bytes c s (a.toNat + i)).toBitVec)).symm

attribute [local irreducible] bytes listBytes

set_option maxHeartbeats 500000 in
private theorem project_patch {load : Load .linuxRV} {c : Invocation} {s t : RAMMachine}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (off width : Nat) (within : off+width ≤ listBytes (bytes c c.state) (layout load c))
    (write : Nat → BitVec 8)
    (written : ∀ k, k < width →
      t.mem[(c.listPhysical + BitVec.ofNat 64 (off+k)).toNat]? = some (write k))
    (unchanged : ∀ p, (∀ k, k < width → p ≠ (c.listPhysical + BitVec.ofNat 64 (off+k)).toNat) →
      t.mem[p]? = s.mem[p]?) :
    bytes c t = fun q => if c.list.toNat+off ≤ q ∧ q < c.list.toNat+off+width
      then UInt8.ofBitVec (write (q-(c.list.toNat+off))) else bytes c s q := by
  have limit := loans.list
  change c.list.toNat + listBytes (bytes c c.state) (layout load c) ≤ 2^64 at limit
  have virtual (k : Nat) (hk : k < width) :
      (c.list + BitVec.ofNat 64 (off+k)).toNat = c.list.toNat+off+k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off+k < 2^64),
      Nat.mod_eq_of_lt (by omega : c.list.toNat + (off+k) < 2^64)]
    omega
  funext q
  by_cases inside : c.list.toNat+off ≤ q ∧ q < c.list.toNat+off+width
  · let k := q-(c.list.toNat+off)
    have hk : k < width := by dsimp [k]; omega
    have addr : BitVec.ofNat 64 q = c.list + BitVec.ofNat 64 (off+k) := by
      apply BitVec.eq_of_toNat_eq
      rw [virtual k hk, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 2^64)]
      dsimp [k]
      omega
    simp only [if_pos inside, bytes, if_pos (by omega : q < 2^64), addr,
      admitted.listProjection _ (by omega : off+k < listBytes (bytes c c.state) (layout load c)),
      Option.bind, written k hk, Option.getD_some]
    rfl
  · rw [if_neg inside]
    unfold bytes
    by_cases address : q < 2^64
    · rw [if_pos address, if_pos address]
      cases translated : c.translate (BitVec.ofNat 64 q) with
      | none => rfl
      | some physical =>
        simp only [Option.bind]
        apply congrArg (fun b : Option (BitVec 8) => UInt8.ofBitVec (b.getD 0))
        apply unchanged
        intro k hk alias
        have same : physical = c.listPhysical + BitVec.ofNat 64 (off+k) := BitVec.eq_of_toNat_eq alias
        rw [same] at translated
        have qAddress := congrArg BitVec.toNat (admitted.noSynonyms _ _
          (by omega : off+k < listBytes (bytes c c.state) (layout load c)) translated)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt address, virtual k hk] at qAddress
        exact inside ⟨by omega, by omega⟩
    · rw [if_neg address, if_neg address]

theorem projected_word_store {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (off : Nat) (value : Address) (within : off+8 ≤ listBytes (bytes c c.state) (layout load c)) :
    bytes c (patchWord s (c.listPhysical + BitVec.ofNat 64 off) value) =
      fun q => if c.list.toNat+off ≤ q ∧ q < c.list.toNat+off+8 then
        (EthLib.Base.ByteOrder.toLE 8 value.toNat).getD (q-(c.list.toNat+off)) 0 else bytes c s q := by
  have projection := project_patch (s := s) (t := patchWord s (c.listPhysical + BitVec.ofNat 64 off) value) admitted loans off 8 within (fun k => (value >>> (8*k)).setWidth 8)
    (by
      intro k hk
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact patchWord_byte _ _ _ _ hk)
    (by
      intro p outside
      apply patchWord_outside
      intro k hk
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact outside k hk)
  rw [projection]
  funext q
  split
  · rename_i inserted
    rw [littleEndian_byte _ _ (by omega)]
    dsimp only
    rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  · rfl

theorem projected_count_store {load : Load .linuxRV} {c : Invocation} {s : RAMMachine}
    (admitted : Admitted load c) (loans : Loans .linuxRV image (bytes c c.state) (layout load c))
    (value : BitVec 8) :
    bytes c (patchRAM s c.listPhysical value) =
      fun q => if q = c.list.toNat then UInt8.ofBitVec value else bytes c s q := by
  have fits : 1 ≤ listBytes (bytes c c.state) (layout load c) := by
    unfold listBytes RangesRemove.listSize
    dsimp only
    split <;> omega
  have projection := project_patch (s := s) admitted loans 0 1 fits (fun _ => value)
    (by
      intro k hk
      have zero : k = 0 := by omega
      subst k
      simpa using patchRAM_at s c.listPhysical value)
    (by
      intro p outside
      apply patchRAM_outside
      simpa using outside 0 (by decide))
  rw [projection]
  funext q
  simp only [Nat.add_zero]
  by_cases same : q = c.list.toNat
  · subst q
    simp
  · rw [if_neg same, if_neg (by omega)]

end Quic.RangesAdd.RISCV64

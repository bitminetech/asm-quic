import Proofs.QuicTlsHashRISCV64Callee
import Proofs.RISCV64WordRAM

/-! Indexed readback adapted from asm-discv5 Discv5BucketRISCV64Readback. -/
noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
variable {profile : LinkProfile}

private theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem mapped_octet (m : LinuxMapping) (p : Address) (byte : Nat) (within : byte < 8) :
    (mappedBytes m p 8).extractLsb' (8 * byte) 8 = m.byteAt (p + BitVec.ofNat 64 byte) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', mapped_word_bit m p 8 byte i within hi]
  simp [hi]

private theorem spill_byte {p : Placement} {s : RAMMachine} {base : Address} (entry : EntryConditions p profile base s)
    (n i a : Nat) (fit : n ≤ 13) (hit : i < n) (byte : a < 8) :
    (spillMemory p s n).mem[(p.physical (slotAddress s i) + BitVec.ofNat 64 a).toNat]? =
      some ((snapshot s i >>> (8 * a)).setWidth 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spillMemory
    by_cases atEnd : i = n
    · subst i
      exact patchWord_byte _ _ _ _ byte
    · rw [patchWord_outside]
      · exact ih (by omega) (by omega)
      · intro j hj same
        apply entry.platform.separateSlots i (by omega) n (by omega) atEnd a byte j hj
        rw [entry.platform.contiguous i (by omega) a byte, entry.platform.contiguous n (by omega) j hj]
        exact BitVec.eq_of_toNat_eq same

theorem saved_word {p : Placement} {s t : RAMMachine} {base : Address} (entry : EntryConditions p profile base s)
    (i : Nat) (fit : i < 13)
    (same : ∀ j < 112, t.mem[(p.physical (frameBase s + BitVec.ofNat 64 j)).toNat]? =
      (spillMemory p s 13).mem[(p.physical (frameBase s + BitVec.ofNat 64 j)).toNat]?) :
    mappedBytes (view p t) (slotAddress s i) 8 = snapshot s i := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bitFits
  have byteFits : bit / 8 < 8 := by omega
  have inside : bit % 8 < 8 := Nat.mod_lt _ (by decide)
  have bitSplit : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (mapped_octet (view p t) (slotAddress s i) (bit / 8) byteFits)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [inside, decide_true, Bool.true_and, bitSplit] at octet
  rw [octet]
  change ((t.mem[(p.physical (slotAddress s i + BitVec.ofNat 64 (bit / 8))).toNat]?).getD 0).getLsbD _ = _
  have agree := same (8 * i + bit / 8) (by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at agree
  change t.mem[(p.physical (slotAddress s i + BitVec.ofNat 64 (bit / 8))).toNat]? = (spillMemory p s 13).mem[(p.physical (slotAddress s i + BitVec.ofNat 64 (bit / 8))).toNat]? at agree
  rw [agree, entry.platform.contiguous i fit _ byteFits,
    spill_byte entry 13 i _ (by decide) fit byteFits]
  simp [BitVec.getLsbD_ushiftRight, inside, bitSplit]

theorem load_stack_word {p : Placement} {initial s : RAMMachine} {base : Address}
    (e : EntryConditions p profile base initial) (frame : Frame initial s (allowedWrites p initial))
    (i : Nat) (fit : i < 13) (off : Address) (reg : s.regs.get? .x2 = some (frameBase initial))
    (addr : frameBase initial + off = slotAddress initial i) :
    (vmem_read (.Regidx 2) off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (slotAddress initial i) 8)) s := by
  have read : (rX_bits (.Regidx 2)).run s = .ok (frameBase initial) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 _ reg]
  obtain ⟨ram, unmasked⟩ := e.platform.stackRead s frame i fit
  obtain ⟨status, mode, atStatus, mprv, user, trans⟩ := e.platform.readProfile s frame
  have aligned := slot_aligned e i fit
  rw [← addr] at ram unmasked aligned ⊢
  exact registerWordRead (.Regidx 2) read unmasked status mode atStatus mprv user trans ram aligned

theorem execute_stack_load {s t : RAMMachine} (imm : BitVec 12) (dst : regidx) (value : Address)
    (grant : (vmem_read (.Regidx 2) (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst value).run s = .ok () t) :
    (scalar (.LOAD (imm, .Regidx 2, dst, false, 8))).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [scalar, execute_LOAD, run_bind,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind, RETIRE_SUCCESS]
  erw [show extend_value false value = value from BitVec.signExtend_eq value, written]
  rfl

end Quic.TlsHash.RISCV64

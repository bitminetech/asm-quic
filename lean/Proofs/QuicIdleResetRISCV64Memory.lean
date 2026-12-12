import Proofs.QuicIdleResetRISCV64Scalar

noncomputable section

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (apart)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def doneStore (c : Invocation) (s : RAMMachine) (j : Nat) (a v : Word) :=
  put (patchWord (staged c s j) (c.physical a) v) .PC (address c.base (4 * j + 4))

theorem storeStep (c : Invocation) (e : Entry c) (s : RAMMachine) (frame : Frame c s)
    (j : Nat) (word : BitVec 32) (imm : BitVec 12) (src dst : regidx)
    (value ptr a : Word) (catalog : words[j]? = some (word,.STORE (imm,src,dst,8)))
    (pc : s.regs.get? .PC = some (address c.base (4 * j)))
    (loc : ptr + sign_extend (m := 64) imm = a)
    (ptrInput : (rX_bits dst).run s = .ok ptr s)
    (ptrStaged : (rX_bits dst).run (staged c s j) = .ok ptr (staged c s j))
    (source : (rX_bits src).run (staged c s j) = .ok value (staged c s j))
    (allowed : a ∈ writeLocations c) (align : a.toNat % 8 = 0) :
    Fetched s [(address c.base (4 * j),none,some (a,8))] (doneStore c s j a value) ∧
      Frame c (doneStore c s j a value) := by
  let z := staged c s j
  let after := patchWord z (c.physical a) value
  have framed : Frame c z := frameReg frame .nextPC _ (by simp [preserved,ScratchRegister])
  have effect : (execute (.STORE (imm,src,dst,8))).run z = .ok (.Retire_Success ()) after :=
    run_store_word src imm (e.store z framed a allowed) align dst ptrStaged loc source
  have next : after.regs.get? .nextPC = some (address c.base (4 * j + 4)) :=
    (congrArg (fun bank => bank.get? .nextPC) (wordRegs z _ _)).trans (read_put _ _ _)
  have obs : observe s (.STORE (imm,src,dst,8)) = some (address c.base (4 * j),none,some (a,8)) := by
    have addr : ptr + imm.signExtend 64 = a := loc
    simp [observe, pc, regAddress, ptrInput, addr]
  have cpu := e.cpu s frame
  exact ⟨fetched_word c.mapping s after c.base j _ _ _ catalog pc (codeEven c e j)
    (e.fetch s frame j _ catalog) cpu.1 cpu.2 obs effect next,
    frameReg (frameWord e framed a value allowed) .PC _ (by simp [preserved,ScratchRegister])⟩

theorem mappedMemEq (c : Invocation) (s t : RAMMachine) (a : Word) (h : s.mem = t.mem) :
    mappedBytes (liveMap c s) a 8 = mappedBytes (liveMap c t) a 8 := by
  apply mappedCongr
  intro i _
  exact congrArg (fun mem : _ => (mem[(c.physical (address a i)).toNat]?).getD 0) h

theorem mappedWriteOther (c : Invocation) (e : Entry c) (s : RAMMachine)
    (a b value : Word) (write : a ∈ writeLocations c) (read : b ∈ writeLocations c) (ne : a ≠ b) :
    mappedBytes (liveMap c (patchWord s (c.physical a) value)) b 8 = mappedBytes (liveMap c s) b 8 := by
  apply mappedCongr
  intro i hi
  have disj := e.distinctLocal a write b read ne
  change ((patchWord s (c.physical a) value).mem[(c.physical (address b i)).toNat]?).getD 0 =
    (s.mem[(c.physical (address b i)).toNat]?).getD 0
  rw [e.physicalWrite b read i hi]
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply patchWord_outside
  intro j hj eq
  exact disj j hj i hi (BitVec.eq_of_toNat_eq eq.symm)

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


theorem mappedWrite (c : Invocation) (e : Entry c) (s : RAMMachine)
    (loc v : Word) (written : loc ∈ writeLocations c) :
    mappedBytes (liveMap c (patchWord s (c.physical loc) v)) loc 8 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mapped_word_bit _ loc 8 _ _ byte bit]
  have value := patchWord_byte s (c.physical loc) v (i / 8) byte
  have addr := e.physicalWrite loc written (i / 8) byte
  change (((patchWord s (c.physical loc) v).mem[(c.physical (address loc (i/8))).toNat]?).getD 0).getLsbD (i%8) = _
  rw [addr]
  unfold address
  rw [value]
  simp only [Option.getD_some, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, bit, decide_true,
    Bool.true_and]
  simpa only [Nat.add_comm (i % 8)] using congrArg v.getLsbD idx

end Quic.IdleReset.RISCV64

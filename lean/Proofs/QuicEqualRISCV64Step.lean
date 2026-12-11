import Expected.QuicEqualRISCV64Step
import Proofs.QuicEqualRISCV64Fetch

noncomputable section
namespace Quic.Equal.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

private theorem loadEffect (s : RAMMachine) (src dst : regidx) (word : Address) (t : RAMMachine)
    (read : (vmem_read src 0 8 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (written : (wX_bits dst word).run s = .ok () t) :
    (execute_LOAD 0 src dst false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value false word = word from BitVec.signExtend_eq word, written]
  rfl

private theorem storeEffect (s : RAMMachine) (word : Address) (t : RAMMachine)
    (read : (rX_bits (.Regidx 14)).run s = .ok word s)
    (written : (vmem_write (.Regidx 13) 0 8 word (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (.Regidx 14) (.Regidx 13) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, written]
  rfl

private theorem finishStep (s t : RAMMachine) (pc : Address) (width : Nat) (inst : instruction)
    (atPC : s.regs.get? .PC = some pc)
    (effect : (scalar inst).run (put s .nextPC (pc + BitVec.ofNat 64 width)) = .ok (.Retire_Success ()) t)
    (next : t.regs.get? .nextPC = some (pc + BitVec.ofNat 64 width)) :
    (retireDecoded scalar width inst).run s = .ok true (put t .PC (pc + BitVec.ofNat 64 width)) := by
  have getPC : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ atPC
  simp only [retireDecoded, run_bind, getPC, run_next_pc, effect, run_tick _ _ next, run_pure]

theorem loadWord : WordLoadExpected := by
  intro mapping s pc word loaded atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 0 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s loaded pc 2 _ atPC (loadEffect staged _ _ word loaded read written) next

theorem storeWord : WordStoreExpected := by
  intro mapping s pc word stored atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 32 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s stored pc 2 _ atPC (storeEffect staged word stored read written) next

private theorem byteLoadEffect (s : RAMMachine) (src dst : regidx) (byte : BitVec 8) (t : RAMMachine)
    (read : (vmem_read src 0 1 (.Load .Data) false false false).run s = .ok (.Ok byte) s)
    (written : (wX_bits dst (byte.zeroExtend 64)).run s = .ok () t) :
    (execute_LOAD 0 src dst true 1).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value true byte = byte.zeroExtend 64 from rfl, written]
  rfl

theorem loadByte : ByteLoadExpected := by
  intro mapping s pc byte loaded off src dst site atPC aligned compressed pads image staged read written next
  have member : off ∈ sites := by cases site <;> decide
  have decoded := fetch_decode mapping s pc off member atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  cases site <;>
    exact finishStep s loaded pc 4 _ atPC (byteLoadEffect staged _ _ byte loaded read written) next

theorem resumeLink : ReturnExpected := by
  intro mapping s pc target atPC atLink pcAligned targetAligned misa supervisor machine privilege image
  let staged := put s .nextPC (pc + 2#64)
  have decoded := fetch_decode mapping s pc 42 (by decide) atPC pcAligned
    (zca_enabled s misa)
    (landing_pads_disabled s privilege (user_landing_disabled s misa supervisor machine)) image
  unfold fetchedStep
  rw [run_bind, decoded]
  have link : staged.regs.get? .x1 = some target :=
    (read_put_other s .nextPC .x1 _ (by decide)).trans atLink
  have result := run_link_return staged target (pc + 2#64) link (read_put _ _ _) targetAligned
    (zca_after_nextPC s _ misa) (landing_pads_after_nextPC s _ misa supervisor machine privilege)
  have getPC : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ atPC
  change (retireDecoded scalar 2 (.JALR (0, .Regidx 1, .Regidx 0))).run s = _
  simp only [retireDecoded, run_bind, getPC, run_next_pc, scalar, ← show staged = put s .nextPC (pc + 2#64) from rfl,
    result, run_tick _ _ (read_put _ _ _), run_pure]
  simp [staged, put]
  apply Std.ExtDHashMap.ext_get?
  intro r
  by_cases h : Register.nextPC = r <;> simp [h, Std.ExtDHashMap.get?_insert]

theorem advance : AdvanceExpected := by
  intro mapping s pc value addend offset reg isGPR site atPC regValue aligned compressed pads image next
  let staged := put s .nextPC next
  have member : offset ∈ sites := by cases site <;> decide
  have decoded := fetch_decode mapping s pc offset member atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  cases site
  all_goals
    first
    | have read : staged.regs.get? .x10 = some value :=
        (read_put_other _ _ _ _ (by decide)).trans regValue
      have rx : (rX_bits (.Regidx 10)).run staged = .ok value staged := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x10 value read]
      apply finishStep s _ pc 2 _ atPC
      · change (execute_ITYPE _ (.Regidx 10) (.Regidx 10) .ADDI).run staged = _
        simp only [execute_ITYPE, run_bind, run_pure, rx]
        rfl
      · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    | have read : staged.regs.get? .x11 = some value :=
        (read_put_other _ _ _ _ (by decide)).trans regValue
      have rx : (rX_bits (.Regidx 11)).run staged = .ok value staged := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 value read]
      apply finishStep s _ pc 2 _ atPC
      · change (execute_ITYPE _ (.Regidx 11) (.Regidx 11) .ADDI).run staged = _
        simp only [execute_ITYPE, run_bind, run_pure, rx]
        rfl
      · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    | have read : staged.regs.get? .x12 = some value :=
        (read_put_other _ _ _ _ (by decide)).trans regValue
      have rx : (rX_bits (.Regidx 12)).run staged = .ok value staged := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x12 value read]
      apply finishStep s _ pc 2 _ atPC
      · change (execute_ITYPE _ (.Regidx 12) (.Regidx 12) .ADDI).run staged = _
        simp only [execute_ITYPE, run_bind, run_pure, rx]
        rfl
      · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
theorem sourceDecoded {mapping : LinuxMapping} {s : RAMMachine} {pc : Address}
    {offset : Nat} (live : Live mapping s pc offset) (member : offset ∈ sites) :
    fetchDecode.run s = .ok (expandedAt offset) s :=
  fetch_decode mapping s pc offset member live.atPC live.aligned
    (zca_enabled s live.misa)
    (landing_pads_disabled s live.user (user_landing_disabled s live.misa live.supervisor live.machine))
    live.image

private theorem afterStaging (s : RAMMachine) (next target : Address) :
    put (put s .nextPC next) .nextPC target = put s .nextPC target := by
  simp [put]
  apply Std.ExtDHashMap.ext_get?
  intro r
  by_cases h : Register.nextPC = r <;> simp [h, Std.ExtDHashMap.get?_insert]

private theorem jumpEffect (s : RAMMachine) (pc next : Address) (offset : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL offset (.Regidx 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) offset)) := by
  have zeroWrite (m : RAMMachine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    permit_jump s _ aligned compressed, zeroWrite]

theorem backwardJump : JumpExpected := by
  intro mapping s pc offset delta site disp live aligned
  subst offset
  subst delta
  let staged := put s .nextPC (pc + 2#64)
  have member : 26 ∈ sites := by decide
  unfold fetchedStep
  rw [run_bind, sourceDecoded live member]
  have readPC : staged.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide)).trans live.atPC
  have getPC : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ live.atPC
  have finish (imm : BitVec 21) (addend : Address)
      (same : sign_extend (m := 64) imm = addend)
      (even : Sail.BitVec.access (pc + addend) 0 = 0#1) :
      (retireDecoded scalar 2 (.JAL (imm, .Regidx 0))).run s =
        .ok true (put (put s .nextPC (pc + addend)) .PC (pc + addend)) := by
    have effect := jumpEffect staged pc (pc + 2#64) imm readPC (read_put _ _ _)
      (by simpa only [same] using even) (zca_after_nextPC s _ live.misa)
    rw [same] at effect
    simp only [retireDecoded, run_bind, getPC, run_next_pc, scalar, ← show staged = put s .nextPC (pc + 2#64) from rfl]
    erw [effect]
    simp only [run_bind, run_tick _ _ (read_put _ _ _), run_pure, staged, afterStaging]
  exact finish (-22) (-22) (by decide +kernel) aligned

theorem clearRegister : ClearExpected := by
  intro mapping s pc off reg isGPR site live next
  have member : off ∈ sites := by cases site <;> decide
  unfold fetchedStep
  rw [run_bind, sourceDecoded live member]
  cases site <;> apply finishStep s _ pc 2 _ live.atPC <;>
    first | rfl | exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

private theorem finishBranch {mapping : LinuxMapping} {s : RAMMachine} {pc : Address}
    {offset : Nat} (live : Live mapping s pc offset) (width : Nat) (inst : instruction)
    (delta : Address) (taken : Bool)
    (retire : ∀ staged, staged = put s .nextPC (pc + BitVec.ofNat 64 width) →
      (scalar inst).run staged = .ok (.Retire_Success ())
        (if taken then put staged .nextPC (pc + delta) else staged)) :
    (retireDecoded scalar width inst).run s = .ok true (branchResult s pc width delta taken) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ live.atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, retire _ rfl]
  cases taken <;> simp [branchResult, run_tick _ _ (read_put _ _ _), afterStaging]

theorem branch : BranchExpected := by
  intro mapping s pc count live value aligned
  unfold fetchedStep
  rw [run_bind, sourceDecoded live (by decide)]
  apply finishBranch live 2 _ 24 (count == 0)
  intro staged eq
  subst staged
  let t := put s .nextPC (pc + 2#64)
  have at12 : t.regs.get? .x12 = some count := (read_put_other _ _ _ _ (by decide)).trans value
  have r12 : (rX_bits (.Regidx 12)).run t = .ok count t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x12 count at12]
  have r0 : (rX_bits (.Regidx 0)).run t = .ok 0 t := rfl
  have readPC : t.regs.get? .PC = some pc :=
    (read_put_other _ _ _ _ (by decide)).trans live.atPC
  have permit := permit_jump t (pc + 24#64) aligned (zca_after_nextPC s _ live.misa)
  change (execute_BTYPE 24 (.Regidx 0) (.Regidx 12) .BEQ).run t = _
  simp only [execute_BTYPE, run_bind, r12, r0, run_pure]
  split
  · simp only [run_bind, run_read t .PC pc readPC]
    exact permit
  · rfl

theorem xorStep : XorExpected := by
  intro mapping s pc a b live atA atB next
  let t := put s .nextPC next
  have aVal : t.regs.get? .x15 = some a :=
    (read_put_other _ _ _ _ (by decide)).trans atA
  have bVal : t.regs.get? .x16 = some b :=
    (read_put_other _ _ _ _ (by decide)).trans atB
  have ra : (rX_bits (.Regidx 15)).run t = .ok a t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x15 a aVal]
  have rb : (rX_bits (.Regidx 16)).run t = .ok b t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x16 b bVal]
  unfold fetchedStep
  rw [run_bind, sourceDecoded live (by decide)]
  apply finishStep s _ pc 4 _ live.atPC
  · change (execute_RTYPE (.Regidx 16) (.Regidx 15) (.Regidx 15) .XOR).run t = _
    simp only [execute_RTYPE, run_bind, ra, rb, run_pure]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem orStep : OrExpected := by
  intro mapping s pc acc diff live atAcc atDiff next
  let t := put s .nextPC next
  have accVal : t.regs.get? .x14 = some acc :=
    (read_put_other _ _ _ _ (by decide)).trans atAcc
  have diffVal : t.regs.get? .x15 = some diff :=
    (read_put_other _ _ _ _ (by decide)).trans atDiff
  have ra : (rX_bits (.Regidx 14)).run t = .ok acc t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x14 acc accVal]
  have rb : (rX_bits (.Regidx 15)).run t = .ok diff t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x15 diff diffVal]
  unfold fetchedStep
  rw [run_bind, sourceDecoded live (by decide)]
  apply finishStep s _ pc 2 _ live.atPC
  · change (execute_RTYPE (.Regidx 15) (.Regidx 14) (.Regidx 14) .OR).run t = _
    simp only [execute_RTYPE, run_bind, ra, rb, run_pure]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem compareStep : CompareExpected := by
  intro mapping s pc acc live atAcc next
  let t := put s .nextPC next
  have value : t.regs.get? .x14 = some acc :=
    (read_put_other _ _ _ _ (by decide)).trans atAcc
  have ra : (rX_bits (.Regidx 14)).run t = .ok acc t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x14 acc value]
  have comparison : zero_extend (m := 64) (bool_to_bit (zopz0zI_u acc 1)) =
      (if acc = 0 then 1 else 0) := by
    by_cases zero : acc = 0
    · subst acc
      decide +kernel
    · have bits : acc.toNat ≠ 0 := fun eq => zero (BitVec.eq_of_toNat_eq eq)
      have large : ¬ (acc.toNat < 1) := by omega
      have off : zopz0zI_u acc 1 = false := by
        unfold zopz0zI_u
        rw [Bool.eq_false_iff]
        change decide (Int.ofNat acc.toNat < 1) ≠ true
        intro equal
        have impossible : Int.ofNat acc.toNat < Int.ofNat 1 := of_decide_eq_true equal
        exact large (Int.ofNat_lt.mp impossible)
      rw [if_neg zero, off]
      rfl
  unfold fetchedStep
  rw [run_bind, sourceDecoded live (by decide)]
  apply finishStep s _ pc 4 _ live.atPC
  · change (execute_ITYPE 1 (.Regidx 14) (.Regidx 14) .SLTIU).run t = _
    simp only [execute_ITYPE, run_bind, ra, run_pure]
    rw [show sign_extend (m := 64) (1 : BitVec 12) = (1 : Address) by decide +kernel]
    rw [comparison]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

end Quic.Equal.RISCV64

import Expected.QuicCopyRISCV64Word
import Proofs.QuicCopyRISCV64Fetch

noncomputable section
namespace Quic.Copy.RISCV64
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
    (read : (rX_bits (.Regidx 15)).run s = .ok word s)
    (written : (vmem_write (.Regidx 10) 0 8 word (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (.Regidx 15) (.Regidx 10) 8).run s = .ok (.Retire_Success ()) t := by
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
  intro mapping s pc offset src dst word loaded choice atPC aligned compressed pads image staged read written next
  have member : offset ∈ sites := by
    rcases choice with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
  have decoded := fetch_decode mapping s pc offset member atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  rcases choice with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals exact finishStep s loaded pc 2 _ atPC (loadEffect staged _ _ word loaded read written) next

theorem storeWord : WordStoreExpected := by
  intro mapping s pc word stored atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 18 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s stored pc 2 _ atPC (storeEffect staged word stored read written) next

private theorem byteLoadEffect (s : RAMMachine) (word : BitVec 8) (t : RAMMachine)
    (read : (vmem_read (.Regidx 11) 0 1 (.Load .Data) false false false).run s = .ok (.Ok word) s)
    (written : (wX_bits (.Regidx 15) (word.zeroExtend 64)).run s = .ok () t) :
    (execute_LOAD 0 (.Regidx 11) (.Regidx 15) true 1).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  simp only [run_bind]
  erw [show extend_value true word = word.zeroExtend 64 from rfl, written]
  rfl

private theorem byteStoreEffect (s : RAMMachine) (word : Address) (t : RAMMachine)
    (read : (rX_bits (.Regidx 15)).run s = .ok word s)
    (written : (vmem_write (.Regidx 10) 0 1 (word.truncate 8) (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (.Regidx 15) (.Regidx 10) 1).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (1 * 8) =
      word.truncate 8 := rfl
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, written]
  rfl

theorem loadByte : ByteLoadExpected := by
  intro mapping s pc byte loaded atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 30 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s loaded pc 4 _ atPC (byteLoadEffect staged byte loaded read written) next

theorem storeByte : ByteStoreExpected := by
  intro mapping s pc word stored atPC aligned compressed pads image staged read written next
  have decoded := fetch_decode mapping s pc 34 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  exact finishStep s stored pc 4 _ atPC (byteStoreEffect staged word stored read written) next

theorem resumeLink : ReturnExpected := by
  intro mapping s pc target atPC atLink pcAligned targetAligned misa supervisor machine privilege image
  let staged := put s .nextPC (pc + 2#64)
  have decoded := fetch_decode mapping s pc 48 (by decide) atPC pcAligned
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

theorem setSuccess : SuccessExpected := by
  intro mapping s pc atPC aligned compressed pads image next
  have decoded := fetch_decode mapping s pc 46 (by decide) atPC aligned compressed pads image
  unfold fetchedStep
  rw [run_bind, decoded]
  apply finishStep s _ pc 2 _ atPC
  · rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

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

private theorem sourceDecoded {mapping : LinuxMapping} {s : RAMMachine} {pc : Address}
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
  intro mapping s pc offset delta choice live aligned
  let staged := put s .nextPC (pc + 2#64)
  have member : offset ∈ sites := by rcases choice with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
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
  rcases choice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact finish (-14) (-14) (by decide +kernel) aligned
  · exact finish (-16) (-16) (by decide +kernel) aligned

theorem setup : SetupExpected := by
  refine ⟨?_, ?_, ?_⟩
  · intro mapping s pc a b live r10 r11
    unfold fetchedStep
    rw [run_bind, sourceDecoded live (by decide)]
    let staged := put s .nextPC (pc + 4#64)
    have at10 : staged.regs.get? .x10 = some a :=
      (read_put_other _ _ _ _ (by decide)).trans r10
    have at11 : staged.regs.get? .x11 = some b :=
      (read_put_other _ _ _ _ (by decide)).trans r11
    have ra : (rX_bits (.Regidx 10)).run staged = .ok a staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x10 a at10]
    have rb : (rX_bits (.Regidx 11)).run staged = .ok b staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 b at11]
    apply finishStep s _ pc 4 _ live.atPC
    · change (execute_RTYPE (.Regidx 11) (.Regidx 10) (.Regidx 13) .OR).run staged = _
      simp only [execute_RTYPE, run_bind, run_pure, ra, rb]
      rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · intro mapping s pc a live r13
    unfold fetchedStep
    rw [run_bind, sourceDecoded live (by decide)]
    let staged := put s .nextPC (pc + 2#64)
    have at13 : staged.regs.get? .x13 = some a :=
      (read_put_other _ _ _ _ (by decide)).trans r13
    have ra : (rX_bits (.Regidx 13)).run staged = .ok a staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x13 a at13]
    apply finishStep s _ pc 2 _ live.atPC
    · change (execute_ITYPE 7 (.Regidx 13) (.Regidx 13) .ANDI).run staged = _
      simp only [execute_ITYPE, run_bind, run_pure, ra]
      rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · intro mapping s pc live
    unfold fetchedStep
    rw [run_bind, sourceDecoded live (by decide)]
    apply finishStep s _ pc 2 _ live.atPC
    · rfl
    · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

private theorem finishBranch {mapping : LinuxMapping} {s : RAMMachine} {pc : Address}
    {offset : Nat} (live : Live mapping s pc offset) (width : Nat) (inst : instruction)
    (delta : Address) (taken : Bool)
    (retire : ∀ staged, staged = put s .nextPC (pc + BitVec.ofNat 64 width) →
      (scalar inst).run staged = .ok (.Retire_Success ())
        (if taken then put staged .nextPC (pc + delta) else staged)) :
    (retireDecoded scalar width inst).run s = .ok true (branchResult s pc width delta taken) := by
  have readPC : (get_arch_pc ()).run s = .ok pc s := run_read _ _ _ live.atPC
  simp only [retireDecoded, run_bind, readPC, run_next_pc, retire _ rfl]
  cases taken <;> simp [branchResult, run_bind, run_tick _ _ (read_put _ _ _), run_pure, afterStaging]

theorem branch : BranchExpected := by
  refine ⟨?_, ?_, ?_⟩
  · intro mapping s pc alignment live value aligned
    unfold fetchedStep
    rw [run_bind, sourceDecoded live (by decide)]
    apply finishBranch live 2 _ 20 (alignment != 0)
    intro staged eq
    subst staged
    let t := put s .nextPC (pc + 2#64)
    have at13 : t.regs.get? .x13 = some alignment :=
      (read_put_other _ _ _ _ (by decide)).trans value
    have r13 : (rX_bits (.Regidx 13)).run t = .ok alignment t := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x13 alignment at13]
    have r0 : (rX_bits (.Regidx 0)).run t = .ok 0 t := rfl
    have readPC : t.regs.get? .PC = some pc :=
      (read_put_other _ _ _ _ (by decide)).trans live.atPC
    have permit := permit_jump t (pc + 20#64) aligned (zca_after_nextPC s _ live.misa)
    change (execute_BTYPE 20 (.Regidx 0) (.Regidx 13) .BNE).run t = _
    simp only [execute_BTYPE, run_bind, r13, r0, run_pure]
    split
    · simp only [run_bind, run_read t .PC pc readPC]
      exact permit
    · rfl
  · intro mapping s pc count width live atCount atWidth aligned
    unfold fetchedStep
    rw [run_bind, sourceDecoded live (by decide)]
    apply finishBranch live 4 _ 16 (decide (count.toNat < width.toNat))
    intro staged eq
    subst staged
    let t := put s .nextPC (pc + 4#64)
    have at12 : t.regs.get? .x12 = some count := (read_put_other _ _ _ _ (by decide)).trans atCount
    have at14 : t.regs.get? .x14 = some width := (read_put_other _ _ _ _ (by decide)).trans atWidth
    have r12 : (rX_bits (.Regidx 12)).run t = .ok count t := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x12 count at12]
    have r14 : (rX_bits (.Regidx 14)).run t = .ok width t := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x14 width at14]
    have readPC : t.regs.get? .PC = some pc :=
      (read_put_other _ _ _ _ (by decide)).trans live.atPC
    have permit := permit_jump t (pc + 16#64) aligned (zca_after_nextPC s _ live.misa)
    have condition : zopz0zI_u count width = decide (count.toNat < width.toNat) := by
      simp [zopz0zI_u, Sail.BitVec.toNatInt]
    change (execute_BTYPE 16 (.Regidx 14) (.Regidx 12) .BLTU).run t = _
    simp only [execute_BTYPE, run_bind, r12, r14, run_pure, condition]
    split
    · simp only [run_bind, run_read t .PC pc readPC]
      exact permit
    · rfl
  · intro mapping s pc count live value aligned
    unfold fetchedStep
    rw [run_bind, sourceDecoded live (by decide)]
    apply finishBranch live 2 _ 18 (count == 0)
    intro staged eq
    subst staged
    let t := put s .nextPC (pc + 2#64)
    have at12 : t.regs.get? .x12 = some count := (read_put_other _ _ _ _ (by decide)).trans value
    have r12 : (rX_bits (.Regidx 12)).run t = .ok count t := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x12 count at12]
    have r0 : (rX_bits (.Regidx 0)).run t = .ok 0 t := rfl
    have readPC : t.regs.get? .PC = some pc :=
      (read_put_other _ _ _ _ (by decide)).trans live.atPC
    have permit := permit_jump t (pc + 18#64) aligned (zca_after_nextPC s _ live.misa)
    change (execute_BTYPE 18 (.Regidx 0) (.Regidx 12) .BEQ).run t = _
    simp only [execute_BTYPE, run_bind, r12, r0, run_pure]
    split
    · simp only [run_bind, run_read t .PC pc readPC]
      exact permit
    · rfl

end Quic.Copy.RISCV64

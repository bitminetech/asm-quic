import Expected.QuicHandleRV
import Proofs.QuicHandleContract
import Proofs.QuicHandleArithmetic
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.Handle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 1048576
set_option maxHeartbeats 20000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem executableFeatures (s : RAMMachine)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (currentlyEnabled .Ext_M).run s = .ok true s ∧
      (currentlyEnabled .Ext_Zmmul).run s = .ok true s := by
  have mul : (currentlyEnabled .Ext_M).run s = .ok true s := by
    simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
    rw [show (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1) = true by decide +kernel]
  refine ⟨mul, ?_⟩
  simp only [currentlyEnabled, run_bind, run_pure, run_read s .misa _ misa]
  rw [show (hartSupports .Ext_Zmmul ||
    (hartSupports .Ext_M && _get_Misa_M 0x800000000014112d#64 == 1#1)) = true by decide +kernel]

private theorem decodeMul (s : RAMMachine) (i : BitVec 3)
    (known : i = 0 ∨ i = 3) :
    (encdec_mul_op_backwards i).run s =
      .ok (if i = 0 then ⟨.Low, .Signed, .Signed⟩ else ⟨.High, .Unsigned, .Unsigned⟩) s := by
  rcases known with rfl | rfl <;> rfl


private def mulOp : mul_op := ⟨.Low, .Signed, .Signed⟩

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 6)).run s = .ok data s)
    (write : (vmem_write (r 14) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 6) (r 14) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

/-- Eight-byte ordinary-RAM store through Sail's translation/write path.
The pinned sibling adapter supplies the explicit platform write lease. -/
private theorem store64_mapped (s : RAMMachine) (address physical data : BitVec 64)
    (ram : Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical)
    (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x14 = some address)
    (source : s.regs.get? .x6 = some data) :
    (execute_STORE 0 (r 6) (r 14) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 14)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 address pointer]
  have rd : (rX_bits (r 6)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 14) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 14#5)).run s = .ok address s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ data rd access



private def advance (s : RAMMachine) (pc : Address) (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (put s .nextPC pc) reg value) .PC pc

private theorem frame_advance (footprint : Nat → Prop) (s : RAMMachine) (pc : Address)
    (reg : Register) (v : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame footprint s (advance s pc reg v) := by
  unfold advance
  exact frame_trans (frame_put footprint s .nextPC pc (by simp [ScratchRegister]))
    (frame_trans (frame_put footprint _ reg v scratch)
      (frame_put footprint _ .PC pc (by simp [ScratchRegister])))

private theorem frameStage (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (pc : Address) :
    ProtectedFrame c.footprint c.p.entry (put s .nextPC pc) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem fetch_at (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 i)) :
    (fetch ()).run s = .ok (if isRVC (imageHalf i) then .F_RVC (imageHalf i)
      else .F_Base (imageHalf (i+2) ++ imageHalf i)) s := by
  obtain ⟨word, low, upper⟩ := c.codeScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code i hi) c.misa pc (c.codeAligned i hi)

private theorem landing_disabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v factor : Address) :
    mult_to_bits_half .Signed .Signed v factor .Low = v * factor := by
  change ((BitVec.ofInt 129 (v.toInt * factor.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem decode0 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0006b283).run s = .ok (.LOAD (0, r 13, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode1 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0005b303).run s = .ok (.LOAD (0, r 11, r 6, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x40628333).run s = .ok (.RTYPE (r 6, r 5, r 6, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode3 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x005502b3).run s = .ok (.RTYPE (r 5, r 10, r 5, .ADD)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0002e283).run s = .ok (.LOAD (0, r 5, r 5, true, 4)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode5 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00063383).run s = .ok (.LOAD (0, r 12, r 7, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode6 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x16000793).run s = .ok (.ITYPE (352, r 0, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode7 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00f38863).run s = .ok (.BTYPE (16, r 15, r 7, .BEQ)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0001a7b7).run s = .ok (.UTYPE (26, r 15, .LUI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode9 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01b78793).run s = .ok (.ITYPE (27, r 15, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00c0006f).run s = .ok (.JAL (12, r 0)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode11 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x000ba7b7).run s = .ok (.UTYPE (186, r 15, .LUI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x2e978793).run s = .ok (.ITYPE (745, r 15, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode13 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (encdec_backwards 0x02f30333).run s = .ok (.MUL (r 15, r 6, r 6, mulOp)) s := by
  obtain ⟨mul, zmmul⟩ := executableFeatures s misa
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte, mul, zmmul,
      show Sail.BitVec.extractLsb (0x02f30333 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
      decodeMul s 0 (Or.inl rfl)]
  rfl

private theorem decode14 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01c35313).run s = .ok (.SHIFTIOP (28, r 6, r 6, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode15 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02029293).run s = .ok (.SHIFTIOP (32, r 5, r 5, .SLLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00536333).run s = .ok (.RTYPE (r 5, r 6, r 6, .OR)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode17 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00673023).run s = .ok (.STORE (0, r 6, r 14, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode18 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00000513).run s = .ok (.ITYPE (0, r 0, r 10, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode19 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00008067).run s = .ok (.JALR (0, r 1, r 0)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl


@[simp] private theorem patchRegs (s : RAMMachine) (physical word : Address) :
    (patchWord s physical word).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

private theorem evenOffset (c : Context) (off : Nat) (member : off ∈ offsets) :
    Sail.BitVec.access (c.p.pc + BitVec.ofNat 64 off) 0 = 0#1 :=
  c.codeAligned off member

private theorem retireAt (c : Context) {s after : RAMMachine}
    (off : Nat) (site : off ∈ offsets) (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 off))
    (word : BitVec 32) (known : ((imageHalf (off+2) ++ imageHalf off) : BitVec 32) = word)
    (full : isRVC (imageHalf off) = false)
    (instruction : instruction) (decoded : (encdec_backwards word).run s = .ok instruction s)
    (next : Address)
    (execution : (executeSite instruction).run (put s .nextPC ((c.p.pc + BitVec.ofNat 64 off) + 4)) =
      .ok (.Retire_Success ()) after)
    (nextPC : after.regs.get? .nextPC = some next) :
    (retireFetched executeSite).run s = .ok true (put after .PC next) := by
  have fetched := fetch_at c off site frame pc
  simp only [full, Bool.false_eq_true, if_false, known] at fetched
  exact retire_base executeSite word instruction _ next pc fetched decoded execution nextPC

private theorem read64 (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (reg : regidx) (ptr : Address)
    (source : (rX_bits reg).run s = .ok ptr s)
    (scope : c.scope ptr 8 (.Load .Data)) (ram : OrdinaryRead c.mapping c.p.entry ptr 8 (.Load .Data))
    (unmasked : (transform_effective_address (.Virtaddr ptr) (.Load .Data)).run c.p.entry =
      .ok (.Virtaddr ptr) c.p.entry) (aligned : ptr.toNat % 8 = 0) :
    (vmem_read reg 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping ptr 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' := (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user := (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have mem := c.platform.transport _ _ _ _ _ frame.1 frame.2 scope ram
  have unm := c.platform.transformLoad _ _ _ frame.1 unmasked
  have read := registerWordRead reg source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using mem)
    (by simpa using aligned)
  simpa using read

private theorem readGeneration (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits (r 5)).run s = .ok c.p.generationPtr s) :
    (vmem_read (r 5) 0 4 (.Load .Data) false false false).run s =
      .ok (.Ok c.p.generation) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' := (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user := (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have mem := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.generationScope c.generationLoad
  have unm := c.platform.transformLoad _ _ _ frame.1 c.generationUnmasked
  have read := registerWidth4Read (r 5) source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using mem)
    (by simpa using c.generationAligned)
  simpa [c.generation] using read

private theorem executeDirectJump (s : RAMMachine) (imm : BitVec 21) (pc next : Address)
    (pcReg : s.regs.get? .PC = some pc) (nextReg : s.regs.get? .nextPC = some next)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1) :
    (execute_JAL imm (r 0)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + sign_extend (m := 64) imm)) := by
  have readNext : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next nextReg
  simp only [execute_JAL, run_bind, readNext, run_read s .PC pc pcReg, run_pure,
    permit_jump s _ aligned compressed]
  rfl

private theorem executeBranch (s : RAMMachine) (pc stride : Address)
    (pcReg : s.regs.get? .PC = some pc)
    (first : (rX_bits (r 7)).run s = .ok stride s)
    (second : (rX_bits (r 15)).run s = .ok 352 s)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (aligned : Sail.BitVec.access (pc + 16) 0 = 0#1) :
    (execute_BTYPE 16 (r 15) (r 7) .BEQ).run s =
      .ok (.Retire_Success ()) (if stride = 352 then put s .nextPC (pc + 16) else s) := by
  simp only [execute_BTYPE, run_bind, run_pure, first, second, beq_iff_eq]
  split
  · simpa [run_read s .PC pc pcReg] using permit_jump s (pc + 16) aligned compressed
  · rfl

private theorem connectionPath (load : Load .linuxRV) (s : State) (e : Entry load s)
    (path : (input s.context).stride ≠ 352) :
    ∃ t, registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  let c := s.context
  let p := c.p
  have initialPC : p.entry.regs.get? .PC = some p.pc := c.pc
  have initialState : p.entry.regs.get? .x10 = some p.statePtr := c.stateReg
  have initialTable : p.entry.regs.get? .x11 = some p.tablePtr := c.tableReg
  have initialStride : p.entry.regs.get? .x12 = some p.stridePtr := c.strideReg
  have initialSlot : p.entry.regs.get? .x13 = some p.slotPtr := c.slotReg
  have initialOutput : p.entry.regs.get? .x14 = some p.output := c.outputReg
  let delta := p.slot - p.table
  let generation := p.generation.zeroExtend 64
  let product := delta * (106523 : Address)
  let idx := product >>> (28 : Nat)
  let high := generation <<< (32 : Nat)
  let word := idx ||| high
  have stridePath : p.stride ≠ 352 := c.stride ▸ path
  have scale : multiplier (input c).stride = 106523 := if_neg path
  have correct : word = (input c).word := by
    obtain ⟨layout, _⟩ := e.layout
    unfold word idx high product delta generation
    rw [c.slot, c.table, c.generation, ← scale]
    exact arithmetic layout (input c).generation
  have branch : ((input c).stride == 352) = false := by
    cases h : ((input c).stride == 352)
    · rfl
    · exact (path (beq_iff_eq.mp h)).elim
  let q0 := p.entry
  have f0 : ProtectedFrame c.footprint p.entry q0 := frame_refl _ _
  have pc0 : q0.regs.get? .PC = some (p.pc + (0 : Address)) := by
    simp [q0, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, initialPC, BitVec.add_zero, patchRegs]
  let pre1 := put q0 .nextPC ((p.pc + (0 : Address)) + 4)
  let mid1 := put pre1 .x5 p.slot
  let q1 := put mid1 .PC (p.pc + (4 : Address))
  have preFrame1 := frameStage c f0 ((p.pc + (0 : Address)) + 4)
  have f1 : ProtectedFrame c.footprint p.entry q1 := by
    exact frame_trans preFrame1 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg1_13 : pre1.regs.get? .x13 = some (p.slotPtr) := by
    simp [q0, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, initialPC, BitVec.add_zero, pre1, patchRegs]
  have read1_13 : (rX_bits (r 13)).run pre1 = .ok (p.slotPtr) pre1 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre1 .x13 _ reg1_13]
  have loaded1 := read64 c preFrame1 (r 13) p.slotPtr read1_13
    c.slotScope c.slotLoad c.slotUnmasked c.slotAligned
  rw [← c.slot] at loaded1
  have exec1 : (executeSite (.LOAD (0, r 13, r 5, false, 8))).run pre1 = .ok (.Retire_Success ()) mid1 := by
    change (execute_LOAD 0 (r 13) (r 5) false 8).run pre1 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre1 = .ok () pre1 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded1]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run pre1 = _
    rw [signed_word]
    rfl
  have retired1 : (retireFetched executeSite).run q0 = .ok true q1 :=
    retireAt c 0 (by decide) f0 pc0 0x0006b283 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 13, r 5, false, 8)) (decode0 q0 (landing_disabled c f0)) (p.pc + (4 : Address)) exec1
      (by simp [mid1, pre1, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc1 : q1.regs.get? .PC = some (p.pc + (4 : Address)) := by
    simp [q0, q1, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre2 := put q1 .nextPC ((p.pc + (4 : Address)) + 4)
  let mid2 := put pre2 .x6 p.table
  let q2 := put mid2 .PC (p.pc + (8 : Address))
  have preFrame2 := frameStage c f1 ((p.pc + (4 : Address)) + 4)
  have f2 : ProtectedFrame c.footprint p.entry q2 := by
    exact frame_trans preFrame2 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg2_11 : pre2.regs.get? .x11 = some (p.tablePtr) := by
    simp [q0, q1, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, pre2, patchRegs]
  have read2_11 : (rX_bits (r 11)).run pre2 = .ok (p.tablePtr) pre2 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre2 .x11 _ reg2_11]
  have loaded2 := read64 c preFrame2 (r 11) p.tablePtr read2_11
    c.tableScope c.tableLoad c.tableUnmasked c.tableAligned
  rw [← c.table] at loaded2
  have exec2 : (executeSite (.LOAD (0, r 11, r 6, false, 8))).run pre2 = .ok (.Retire_Success ()) mid2 := by
    change (execute_LOAD 0 (r 11) (r 6) false 8).run pre2 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre2 = .ok () pre2 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded2]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run pre2 = _
    rw [signed_word]
    rfl
  have retired2 : (retireFetched executeSite).run q1 = .ok true q2 :=
    retireAt c 4 (by decide) f1 pc1 0x0005b303 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 11, r 6, false, 8)) (decode1 q1 (landing_disabled c f1)) (p.pc + (8 : Address)) exec2
      (by simp [mid2, pre2, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc2 : q2.regs.get? .PC = some (p.pc + (8 : Address)) := by
    simp [q0, q1, q2, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre3 := put q2 .nextPC ((p.pc + (8 : Address)) + 4)
  let mid3 := put pre3 .x6 delta
  let q3 := put mid3 .PC (p.pc + (12 : Address))
  have preFrame3 := frameStage c f2 ((p.pc + (8 : Address)) + 4)
  have f3 : ProtectedFrame c.footprint p.entry q3 := by
    exact frame_trans preFrame3 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg3_5 : pre3.regs.get? .x5 = some (p.slot) := by
    simp [q0, q1, q2, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, pre3, patchRegs]
  have read3_5 : (rX_bits (r 5)).run pre3 = .ok (p.slot) pre3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre3 .x5 _ reg3_5]
  have reg3_6 : pre3.regs.get? .x6 = some (p.table) := by
    simp [q0, q1, q2, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, pre3, patchRegs]
  have read3_6 : (rX_bits (r 6)).run pre3 = .ok (p.table) pre3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre3 .x6 _ reg3_6]
  have exec3 : (executeSite (.RTYPE (r 6, r 5, r 6, .SUB))).run pre3 = .ok (.Retire_Success ()) mid3 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read3_5, read3_6]
    rfl
  have retired3 : (retireFetched executeSite).run q2 = .ok true q3 :=
    retireAt c 8 (by decide) f2 pc2 0x40628333 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 6, r 5, r 6, .SUB)) (decode2 q2 (landing_disabled c f2)) (p.pc + (12 : Address)) exec3
      (by simp [mid3, pre3, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc3 : q3.regs.get? .PC = some (p.pc + (12 : Address)) := by
    simp [q0, q1, q2, q3, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre4 := put q3 .nextPC ((p.pc + (12 : Address)) + 4)
  let mid4 := put pre4 .x5 p.generationPtr
  let q4 := put mid4 .PC (p.pc + (16 : Address))
  have preFrame4 := frameStage c f3 ((p.pc + (12 : Address)) + 4)
  have f4 : ProtectedFrame c.footprint p.entry q4 := by
    exact frame_trans preFrame4 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg4_10 : pre4.regs.get? .x10 = some (p.statePtr) := by
    simp [q0, q1, q2, q3, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, pre4, patchRegs]
  have read4_10 : (rX_bits (r 10)).run pre4 = .ok (p.statePtr) pre4 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre4 .x10 _ reg4_10]
  have reg4_5 : pre4.regs.get? .x5 = some (p.slot) := by
    simp [q0, q1, q2, q3, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, pre4, patchRegs]
  have read4_5 : (rX_bits (r 5)).run pre4 = .ok (p.slot) pre4 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre4 .x5 _ reg4_5]
  have exec4 : (executeSite (.RTYPE (r 5, r 10, r 5, .ADD))).run pre4 = .ok (.Retire_Success ()) mid4 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read4_10, read4_5]
    rfl
  have retired4 : (retireFetched executeSite).run q3 = .ok true q4 :=
    retireAt c 12 (by decide) f3 pc3 0x005502b3 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 5, r 10, r 5, .ADD)) (decode3 q3 (landing_disabled c f3)) (p.pc + (16 : Address)) exec4
      (by simp [mid4, pre4, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc4 : q4.regs.get? .PC = some (p.pc + (16 : Address)) := by
    simp [q0, q1, q2, q3, q4, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre5 := put q4 .nextPC ((p.pc + (16 : Address)) + 4)
  let mid5 := put pre5 .x5 generation
  let q5 := put mid5 .PC (p.pc + (20 : Address))
  have preFrame5 := frameStage c f4 ((p.pc + (16 : Address)) + 4)
  have f5 : ProtectedFrame c.footprint p.entry q5 := by
    exact frame_trans preFrame5 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg5_5 : pre5.regs.get? .x5 = some (p.generationPtr) := by
    simp [q0, q1, q2, q3, q4, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, pre5, patchRegs]
  have read5_5 : (rX_bits (r 5)).run pre5 = .ok (p.generationPtr) pre5 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre5 .x5 _ reg5_5]
  have loaded5 := readGeneration c preFrame5 read5_5
  have exec5 : (executeSite (.LOAD (0, r 5, r 5, true, 4))).run pre5 = .ok (.Retire_Success ()) mid5 := by
    change (execute_LOAD 0 (r 5) (r 5) true 4).run pre5 = _
    have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre5 = .ok () pre5 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded5]
    rfl
  have retired5 : (retireFetched executeSite).run q4 = .ok true q5 :=
    retireAt c 16 (by decide) f4 pc4 0x0002e283 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 5, r 5, true, 4)) (decode4 q4 (landing_disabled c f4)) (p.pc + (20 : Address)) exec5
      (by simp [mid5, pre5, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc5 : q5.regs.get? .PC = some (p.pc + (20 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre6 := put q5 .nextPC ((p.pc + (20 : Address)) + 4)
  let mid6 := put pre6 .x7 p.stride
  let q6 := put mid6 .PC (p.pc + (24 : Address))
  have preFrame6 := frameStage c f5 ((p.pc + (20 : Address)) + 4)
  have f6 : ProtectedFrame c.footprint p.entry q6 := by
    exact frame_trans preFrame6 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg6_12 : pre6.regs.get? .x12 = some (p.stridePtr) := by
    simp [q0, q1, q2, q3, q4, q5, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, pre6, patchRegs]
  have read6_12 : (rX_bits (r 12)).run pre6 = .ok (p.stridePtr) pre6 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre6 .x12 _ reg6_12]
  have loaded6 := read64 c preFrame6 (r 12) p.stridePtr read6_12
    c.strideScope c.strideLoad c.strideUnmasked c.strideAligned
  rw [← c.stride] at loaded6
  have exec6 : (executeSite (.LOAD (0, r 12, r 7, false, 8))).run pre6 = .ok (.Retire_Success ()) mid6 := by
    change (execute_LOAD 0 (r 12) (r 7) false 8).run pre6 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre6 = .ok () pre6 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded6]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run pre6 = _
    rw [signed_word]
    rfl
  have retired6 : (retireFetched executeSite).run q5 = .ok true q6 :=
    retireAt c 20 (by decide) f5 pc5 0x00063383 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 12, r 7, false, 8)) (decode5 q5 (landing_disabled c f5)) (p.pc + (24 : Address)) exec6
      (by simp [mid6, pre6, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc6 : q6.regs.get? .PC = some (p.pc + (24 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre7 := put q6 .nextPC ((p.pc + (24 : Address)) + 4)
  let mid7 := put pre7 .x15 352
  let q7 := put mid7 .PC (p.pc + (28 : Address))
  have preFrame7 := frameStage c f6 ((p.pc + (24 : Address)) + 4)
  have f7 : ProtectedFrame c.footprint p.entry q7 := by
    exact frame_trans preFrame7 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec7 : (executeSite (.ITYPE (352, r 0, r 15, .ADDI))).run pre7 = .ok (.Retire_Success ()) mid7 := by
    rfl
  have retired7 : (retireFetched executeSite).run q6 = .ok true q7 :=
    retireAt c 24 (by decide) f6 pc6 0x16000793 (by decide +kernel) (by decide +kernel)
      (.ITYPE (352, r 0, r 15, .ADDI)) (decode6 q6 (landing_disabled c f6)) (p.pc + (28 : Address)) exec7
      (by simp [mid7, pre7, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc7 : q7.regs.get? .PC = some (p.pc + (28 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre8 := put q7 .nextPC ((p.pc + (28 : Address)) + 4)
  let mid8 := pre8
  let q8 := put mid8 .PC (p.pc + (32 : Address))
  have preFrame8 := frameStage c f7 ((p.pc + (28 : Address)) + 4)
  have f8 : ProtectedFrame c.footprint p.entry q8 := by
    exact frame_trans preFrame8 (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have reg8_7 : pre8.regs.get? .x7 = some (p.stride) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, pre8, patchRegs]
  have read8_7 : (rX_bits (r 7)).run pre8 = .ok (p.stride) pre8 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre8 .x7 _ reg8_7]
  have reg8_15 : pre8.regs.get? .x15 = some (352) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, pre8, patchRegs]
  have read8_15 : (rX_bits (r 15)).run pre8 = .ok (352) pre8 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre8 .x15 _ reg8_15]
  have exec8 : (executeSite (.BTYPE (16, r 15, r 7, .BEQ))).run pre8 = .ok (.Retire_Success ()) mid8 := by
    have atPC : pre8.regs.get? .PC = some (p.pc + (28 : Address)) := by
      simpa [pre8, put, Std.ExtDHashMap.get?_insert] using pc7
    have aligned : Sail.BitVec.access ((p.pc + (28 : Address)) + 16) 0 = 0#1 := by
      simpa [BitVec.add_assoc] using evenOffset c 44 (by decide)
    have effect := executeBranch pre8 (p.pc + (28 : Address)) p.stride atPC read8_7 read8_15
      (zca_of_frame preFrame8 c.misa) aligned
    simpa only [executeSite, effect, if_neg stridePath, mid8, BitVec.add_assoc]
  have retired8 : (retireFetched executeSite).run q7 = .ok true q8 :=
    retireAt c 28 (by decide) f7 pc7 0x00f38863 (by decide +kernel) (by decide +kernel)
      (.BTYPE (16, r 15, r 7, .BEQ)) (decode7 q7 (landing_disabled c f7)) (p.pc + (32 : Address)) exec8
      (by simp [mid8, pre8, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc8 : q8.regs.get? .PC = some (p.pc + (32 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre9 := put q8 .nextPC ((p.pc + (32 : Address)) + 4)
  let mid9 := put pre9 .x15 106496
  let q9 := put mid9 .PC (p.pc + (36 : Address))
  have preFrame9 := frameStage c f8 ((p.pc + (32 : Address)) + 4)
  have f9 : ProtectedFrame c.footprint p.entry q9 := by
    exact frame_trans preFrame9 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec9 : (executeSite (.UTYPE (26, r 15, .LUI))).run pre9 = .ok (.Retire_Success ()) mid9 := by
    rfl
  have retired9 : (retireFetched executeSite).run q8 = .ok true q9 :=
    retireAt c 32 (by decide) f8 pc8 0x0001a7b7 (by decide +kernel) (by decide +kernel)
      (.UTYPE (26, r 15, .LUI)) (decode8 q8 (landing_disabled c f8)) (p.pc + (36 : Address)) exec9
      (by simp [mid9, pre9, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc9 : q9.regs.get? .PC = some (p.pc + (36 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre10 := put q9 .nextPC ((p.pc + (36 : Address)) + 4)
  let mid10 := put pre10 .x15 106523
  let q10 := put mid10 .PC (p.pc + (40 : Address))
  have preFrame10 := frameStage c f9 ((p.pc + (36 : Address)) + 4)
  have f10 : ProtectedFrame c.footprint p.entry q10 := by
    exact frame_trans preFrame10 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg10_15 : pre10.regs.get? .x15 = some (106496) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, pre10, patchRegs]
  have read10_15 : (rX_bits (r 15)).run pre10 = .ok (106496) pre10 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre10 .x15 _ reg10_15]
  have exec10 : (executeSite (.ITYPE (27, r 15, r 15, .ADDI))).run pre10 = .ok (.Retire_Success ()) mid10 := by
    simp only [executeSite, execute_ITYPE, run_bind, run_pure, read10_15]
    rfl
  have retired10 : (retireFetched executeSite).run q9 = .ok true q10 :=
    retireAt c 36 (by decide) f9 pc9 0x01b78793 (by decide +kernel) (by decide +kernel)
      (.ITYPE (27, r 15, r 15, .ADDI)) (decode9 q9 (landing_disabled c f9)) (p.pc + (40 : Address)) exec10
      (by simp [mid10, pre10, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc10 : q10.regs.get? .PC = some (p.pc + (40 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre11 := put q10 .nextPC ((p.pc + (40 : Address)) + 4)
  let mid11 := put pre11 .nextPC (p.pc + (52 : Address))
  let q11 := put mid11 .PC (p.pc + (52 : Address))
  have preFrame11 := frameStage c f10 ((p.pc + (40 : Address)) + 4)
  have f11 : ProtectedFrame c.footprint p.entry q11 := by
    exact frame_trans preFrame11 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec11 : (executeSite (.JAL (12, r 0))).run pre11 = .ok (.Retire_Success ()) mid11 := by
    have atPC : pre11.regs.get? .PC = some (p.pc + (40 : Address)) := by
      simpa [pre11, put, Std.ExtDHashMap.get?_insert] using pc10
    have atNext : pre11.regs.get? .nextPC = some ((p.pc + (40 : Address)) + 4) := by
      simp [pre11, put, Std.ExtDHashMap.get?_insert]
    have aligned : Sail.BitVec.access ((p.pc + (40 : Address)) + 12) 0 = 0#1 := by
      simpa [BitVec.add_assoc] using evenOffset c 52 (by decide)
    simpa [executeSite, mid11, BitVec.add_assoc] using
      executeDirectJump pre11 12 (p.pc + (40 : Address)) ((p.pc + (40 : Address))+4) atPC atNext
        (zca_of_frame preFrame11 c.misa) aligned
  have retired11 : (retireFetched executeSite).run q10 = .ok true q11 :=
    retireAt c 40 (by decide) f10 pc10 0x00c0006f (by decide +kernel) (by decide +kernel)
      (.JAL (12, r 0)) (decode10 q10 (landing_disabled c f10)) (p.pc + (52 : Address)) exec11
      (by simp [mid11, pre11, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc11 : q11.regs.get? .PC = some (p.pc + (52 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre12 := put q11 .nextPC ((p.pc + (52 : Address)) + 4)
  let mid12 := put pre12 .x6 product
  let q12 := put mid12 .PC (p.pc + (56 : Address))
  have preFrame12 := frameStage c f11 ((p.pc + (52 : Address)) + 4)
  have f12 : ProtectedFrame c.footprint p.entry q12 := by
    exact frame_trans preFrame12 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg12_6 : pre12.regs.get? .x6 = some (delta) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, pre12, patchRegs]
  have read12_6 : (rX_bits (r 6)).run pre12 = .ok (delta) pre12 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre12 .x6 _ reg12_6]
  have reg12_15 : pre12.regs.get? .x15 = some (106523) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, pre12, patchRegs]
  have read12_15 : (rX_bits (r 15)).run pre12 = .ok (106523) pre12 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre12 .x15 _ reg12_15]
  have exec12 : (executeSite (.MUL (r 15, r 6, r 6, mulOp))).run pre12 = .ok (.Retire_Success ()) mid12 := by
    simp only [executeSite, execute_MUL, run_bind, read12_6, read12_15, mulOp,
      mul_op.signed_rs1, mul_op.signed_rs2, mul_op.result_part, run_pure]
    erw [lowMul delta 106523]
    rfl
  have retired12 : (retireFetched executeSite).run q11 = .ok true q12 :=
    retireAt c 52 (by decide) f11 pc11 0x02f30333 (by decide +kernel) (by decide +kernel)
      (.MUL (r 15, r 6, r 6, mulOp)) (decode13 q11 (landing_disabled c f11)
      ((f11.1 .misa (by simp [ScratchRegister])).symm.trans c.misa)) (p.pc + (56 : Address)) exec12
      (by simp [mid12, pre12, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc12 : q12.regs.get? .PC = some (p.pc + (56 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre13 := put q12 .nextPC ((p.pc + (56 : Address)) + 4)
  let mid13 := put pre13 .x6 idx
  let q13 := put mid13 .PC (p.pc + (60 : Address))
  have preFrame13 := frameStage c f12 ((p.pc + (56 : Address)) + 4)
  have f13 : ProtectedFrame c.footprint p.entry q13 := by
    exact frame_trans preFrame13 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg13_6 : pre13.regs.get? .x6 = some (product) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, pre13, patchRegs]
  have read13_6 : (rX_bits (r 6)).run pre13 = .ok (product) pre13 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre13 .x6 _ reg13_6]
  have exec13 : (executeSite (.SHIFTIOP (28, r 6, r 6, .SRLI))).run pre13 = .ok (.Retire_Success ()) mid13 := by
    simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, read13_6]
    rfl
  have retired13 : (retireFetched executeSite).run q12 = .ok true q13 :=
    retireAt c 56 (by decide) f12 pc12 0x01c35313 (by decide +kernel) (by decide +kernel)
      (.SHIFTIOP (28, r 6, r 6, .SRLI)) (decode14 q12 (landing_disabled c f12)) (p.pc + (60 : Address)) exec13
      (by simp [mid13, pre13, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc13 : q13.regs.get? .PC = some (p.pc + (60 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre14 := put q13 .nextPC ((p.pc + (60 : Address)) + 4)
  let mid14 := put pre14 .x5 high
  let q14 := put mid14 .PC (p.pc + (64 : Address))
  have preFrame14 := frameStage c f13 ((p.pc + (60 : Address)) + 4)
  have f14 : ProtectedFrame c.footprint p.entry q14 := by
    exact frame_trans preFrame14 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg14_5 : pre14.regs.get? .x5 = some (generation) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, pre14, patchRegs]
  have read14_5 : (rX_bits (r 5)).run pre14 = .ok (generation) pre14 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre14 .x5 _ reg14_5]
  have exec14 : (executeSite (.SHIFTIOP (32, r 5, r 5, .SLLI))).run pre14 = .ok (.Retire_Success ()) mid14 := by
    simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, read14_5]
    rfl
  have retired14 : (retireFetched executeSite).run q13 = .ok true q14 :=
    retireAt c 60 (by decide) f13 pc13 0x02029293 (by decide +kernel) (by decide +kernel)
      (.SHIFTIOP (32, r 5, r 5, .SLLI)) (decode15 q13 (landing_disabled c f13)) (p.pc + (64 : Address)) exec14
      (by simp [mid14, pre14, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc14 : q14.regs.get? .PC = some (p.pc + (64 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre15 := put q14 .nextPC ((p.pc + (64 : Address)) + 4)
  let mid15 := put pre15 .x6 word
  let q15 := put mid15 .PC (p.pc + (68 : Address))
  have preFrame15 := frameStage c f14 ((p.pc + (64 : Address)) + 4)
  have f15 : ProtectedFrame c.footprint p.entry q15 := by
    exact frame_trans preFrame15 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg15_6 : pre15.regs.get? .x6 = some (idx) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, mid14, pre14, pre15, patchRegs]
  have read15_6 : (rX_bits (r 6)).run pre15 = .ok (idx) pre15 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre15 .x6 _ reg15_6]
  have reg15_5 : pre15.regs.get? .x5 = some (high) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, mid14, pre14, pre15, patchRegs]
  have read15_5 : (rX_bits (r 5)).run pre15 = .ok (high) pre15 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre15 .x5 _ reg15_5]
  have exec15 : (executeSite (.RTYPE (r 5, r 6, r 6, .OR))).run pre15 = .ok (.Retire_Success ()) mid15 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read15_6, read15_5]
    rfl
  have retired15 : (retireFetched executeSite).run q14 = .ok true q15 :=
    retireAt c 64 (by decide) f14 pc14 0x00536333 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 5, r 6, r 6, .OR)) (decode16 q14 (landing_disabled c f14)) (p.pc + (68 : Address)) exec15
      (by simp [mid15, pre15, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc15 : q15.regs.get? .PC = some (p.pc + (68 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre16 := put q15 .nextPC ((p.pc + (68 : Address)) + 4)
  let mid16 := patchWord pre16 p.physical word
  let q16 := put mid16 .PC (p.pc + (72 : Address))
  have preFrame16 := frameStage c f15 ((p.pc + (68 : Address)) + 4)
  have f16 : ProtectedFrame c.footprint p.entry q16 := by
    exact frame_trans preFrame16 (frame_trans (frame_patchWord _ _ _ _ c.separate) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg16_14 : pre16.regs.get? .x14 = some (p.output) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, mid14, pre14, mid15, pre15, pre16, patchRegs]
  have reg16_6 : pre16.regs.get? .x6 = some (word) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, mid14, pre14, mid15, pre15, pre16, patchRegs]
  have exec16 : (executeSite (.STORE (0, r 6, r 14, 8))).run pre16 = .ok (.Retire_Success ()) mid16 := by
    have lease := c.wordPlatform.transport c.p.entry pre16 _ _ preFrame16 c.output
    exact store64_mapped pre16 _ _ _ lease c.outputAligned reg16_14 reg16_6
  have retired16 : (retireFetched executeSite).run q15 = .ok true q16 :=
    retireAt c 68 (by decide) f15 pc15 0x00673023 (by decide +kernel) (by decide +kernel)
      (.STORE (0, r 6, r 14, 8)) (decode17 q15 (landing_disabled c f15)) (p.pc + (72 : Address)) exec16
      (by simp [mid16, pre16, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc16 : q16.regs.get? .PC = some (p.pc + (72 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre17 := put q16 .nextPC ((p.pc + (72 : Address)) + 4)
  let mid17 := put pre17 .x10 0
  let q17 := put mid17 .PC (p.pc + (76 : Address))
  have preFrame17 := frameStage c f16 ((p.pc + (72 : Address)) + 4)
  have f17 : ProtectedFrame c.footprint p.entry q17 := by
    exact frame_trans preFrame17 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec17 : (executeSite (.ITYPE (0, r 0, r 10, .ADDI))).run pre17 = .ok (.Retire_Success ()) mid17 := by
    rfl
  have retired17 : (retireFetched executeSite).run q16 = .ok true q17 :=
    retireAt c 72 (by decide) f16 pc16 0x00000513 (by decide +kernel) (by decide +kernel)
      (.ITYPE (0, r 0, r 10, .ADDI)) (decode18 q16 (landing_disabled c f16)) (p.pc + (76 : Address)) exec17
      (by simp [mid17, pre17, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc17 : q17.regs.get? .PC = some (p.pc + (76 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre18 := put q17 .nextPC ((p.pc + (76 : Address)) + 4)
  let mid18 := put pre18 .nextPC (p.target)
  let q18 := put mid18 .PC (p.target)
  have preFrame18 := frameStage c f17 ((p.pc + (76 : Address)) + 4)
  have exec18 : (executeSite (.JALR (0, r 1, r 0))).run pre18 = .ok (.Retire_Success ()) mid18 := by
    have link : pre18.regs.get? .x1 = some p.target :=
      (preFrame18.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
    have atNext : pre18.regs.get? .nextPC = some ((p.pc + (76 : Address)) + 4) := by
      simp [pre18, put, Std.ExtDHashMap.get?_insert]
    exact run_link_return pre18 p.target ((p.pc + (76 : Address)) + 4) link atNext c.targetAligned
      (zca_of_frame preFrame18 c.misa) (landing_disabled c preFrame18)
  have retired18 : (retireFetched executeSite).run q17 = .ok true q18 :=
    retireAt c 76 (by decide) f17 pc17 0x00008067 (by decide +kernel) (by decide +kernel)
      (.JALR (0, r 1, r 0)) (decode19 q17 (landing_disabled c f17)) (p.target) exec18
      (by simp [mid18, pre18, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  let t := State.mk c q18
  have paths : (retireSteps 0).run s.context.p.entry = .ok true q0 ∧
    (retireSteps 1).run s.context.p.entry = .ok true q1 ∧
    (retireSteps 2).run s.context.p.entry = .ok true q2 ∧
    (retireSteps 3).run s.context.p.entry = .ok true q3 ∧
    (retireSteps 4).run s.context.p.entry = .ok true q4 ∧
    (retireSteps 5).run s.context.p.entry = .ok true q5 ∧
    (retireSteps 6).run s.context.p.entry = .ok true q6 ∧
    (retireSteps 7).run s.context.p.entry = .ok true q7 ∧
    (retireSteps 8).run s.context.p.entry = .ok true q8 ∧
    (retireSteps 9).run s.context.p.entry = .ok true q9 ∧
    (retireSteps 10).run s.context.p.entry = .ok true q10 ∧
    (retireSteps 11).run s.context.p.entry = .ok true q11 ∧
    (retireSteps 12).run s.context.p.entry = .ok true q12 ∧
    (retireSteps 13).run s.context.p.entry = .ok true q13 ∧
    (retireSteps 14).run s.context.p.entry = .ok true q14 ∧
    (retireSteps 15).run s.context.p.entry = .ok true q15 ∧
    (retireSteps 16).run s.context.p.entry = .ok true q16 ∧
    (retireSteps 17).run s.context.p.entry = .ok true q17 ∧
    (retireSteps 18).run s.context.p.entry = .ok true q18 := by
    simp only [retireSteps, run_bind, show s.context.p.entry = q0 from rfl, retired1, retired2, retired3, retired4, retired5, retired6, retired7, retired8, retired9, retired10, retired11, retired12, retired13, retired14, retired15, retired16, retired17, retired18, run_pure, if_true, and_self]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18⟩ := paths
  have run : (retireSteps (steps c)).run s.machine = .ok true t.machine := by
    rw [e.initial]
    simpa only [steps, branch, Bool.false_eq_true, if_false, if_true] using p18
  have atEntry : p.pc = load.actualEntry := e.atEntry
  have initial : s.machine = p.entry := e.initial
  have seen : events s = trace .linuxRV (registered.publicKey load s) := by
    unfold events
    rw [initial]
    have countSteps : steps c = 18 := by simp only [steps, branch, Bool.false_eq_true, if_false, if_true]
    change (List.range (steps c)).map _ = _
    rw [countSteps]
    simp only [show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] by decide, List.map_cons, List.map_nil]
    simp only [observedReg, p, c]
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17]
    simp [registered, Registered.trace, instructionSites, branch, path, countSteps, atEntry, BitVec.add_assoc,
      pc0, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9, pc10, pc11, pc12, pc13, pc14, pc15, pc16, pc17,
      q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7, pre7, q8, mid8, pre8, q9, mid9, pre9, q10, mid10, pre10, q11, mid11, pre11, q12, mid12, pre12, q13, mid13, pre13, q14, mid14, pre14, q15, mid15, pre15, q16, mid16, pre16, q17, mid17, pre17, q18, mid18, pre18, q0,
      put, Std.ExtDHashMap.get?_insert, patchRegs, initialPC, initialSlot, initialTable, initialStride, initialOutput]
    simp [p, c, if_neg (show (input s.context).stride ≠ 352#64 from path)]
  have mem : t.machine.mem = (patchWord s.machine p.physical (input c).word).mem := by
    rw [e.initial]
    change q18.mem = _
    have eq : q18.mem = (patchWord p.entry p.physical word).mem := rfl
    rw [eq, correct]
  refine ⟨t, ⟨rfl, run, seen.symm⟩, ?_, ?_, ?_⟩
  · refine ⟨mem, ?_, ?_⟩
    · intro addr outside
      change t.machine.mem[addr]? = s.machine.mem[addr]?
      rw [mem]
      exact patchWord_outside _ _ _ _ outside
    · intro i hi
      change t.machine.mem[(p.physical + BitVec.ofNat 64 i).toNat]? = _
      rw [mem]
      exact patchWord_byte _ _ _ _ hi
  · constructor
    · change q18.regs.get? .PC = _
      simp [q18, put, Std.ExtDHashMap.get?_insert, show p.target = load.actualCall + 4 from e.link]
    · intro reg atPC atNext at10 at5 at6 at7 at15
      change q18.regs.get? reg = s.machine.regs.get? reg
      rw [e.initial]
      simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7, pre7, q8, mid8, pre8, q9, mid9, pre9, q10, mid10, pre10, q11, mid11, pre11, q12, mid12, pre12, q13, mid13, pre13, q14, mid14, pre14, q15, mid15, pre15, q16, mid16, pre16, q17, mid17, pre17, q18, mid18, pre18,
        patchRegs, put, Std.ExtDHashMap.get?_insert, Ne.symm atPC, Ne.symm atNext,
        Ne.symm at10, Ne.symm at5, Ne.symm at6, Ne.symm at7, Ne.symm at15] <;> rfl
  · change q18.regs.get? .x10 = some 0
    simp [q18, mid18, pre18, q17, mid17, put, Std.ExtDHashMap.get?_insert]

structure ReplayEntry (load : Load .linuxRV) (s : State) : Prop where
  initial : s.machine = s.context.p.entry
  atEntry : s.context.p.pc = load.actualEntry
  entryAligned : s.context.p.pc.toNat % 4 = 0
  layout : StateLayout (input s.context) s.context.p.statePtr s.context.p.tablePtr s.context.p.output
  link : s.context.p.target = load.actualCall + 4

theorem replayStream (load : Load .linuxRV) (s : State) (e : ReplayEntry load s)
    (path : (input s.context).stride = 352) :
    ∃ t, registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  let c := s.context
  let p := c.p
  have initialPC : p.entry.regs.get? .PC = some p.pc := c.pc
  have initialState : p.entry.regs.get? .x10 = some p.statePtr := c.stateReg
  have initialTable : p.entry.regs.get? .x11 = some p.tablePtr := c.tableReg
  have initialStride : p.entry.regs.get? .x12 = some p.stridePtr := c.strideReg
  have initialSlot : p.entry.regs.get? .x13 = some p.slotPtr := c.slotReg
  have initialOutput : p.entry.regs.get? .x14 = some p.output := c.outputReg
  let delta := p.slot - p.table
  let generation := p.generation.zeroExtend 64
  let product := delta * (762601 : Address)
  let idx := product >>> (28 : Nat)
  let high := generation <<< (32 : Nat)
  let word := idx ||| high
  have stridePath : p.stride = 352 := c.stride ▸ path
  have scale : multiplier (input c).stride = 762601 := if_pos path
  have correct : word = (input c).word := by
    obtain ⟨layout, _⟩ := e.layout
    unfold word idx high product delta generation
    rw [c.slot, c.table, c.generation, ← scale]
    exact arithmetic layout (input c).generation
  have branch : ((input c).stride == 352) = true := by
    exact beq_iff_eq.mpr path
  let q0 := p.entry
  have f0 : ProtectedFrame c.footprint p.entry q0 := frame_refl _ _
  have pc0 : q0.regs.get? .PC = some (p.pc + (0 : Address)) := by
    simp [q0, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, initialPC, BitVec.add_zero, patchRegs]
  let pre1 := put q0 .nextPC ((p.pc + (0 : Address)) + 4)
  let mid1 := put pre1 .x5 p.slot
  let q1 := put mid1 .PC (p.pc + (4 : Address))
  have preFrame1 := frameStage c f0 ((p.pc + (0 : Address)) + 4)
  have f1 : ProtectedFrame c.footprint p.entry q1 := by
    exact frame_trans preFrame1 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg1_13 : pre1.regs.get? .x13 = some (p.slotPtr) := by
    simp [q0, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, initialPC, BitVec.add_zero, pre1, patchRegs]
  have read1_13 : (rX_bits (r 13)).run pre1 = .ok (p.slotPtr) pre1 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre1 .x13 _ reg1_13]
  have loaded1 := read64 c preFrame1 (r 13) p.slotPtr read1_13
    c.slotScope c.slotLoad c.slotUnmasked c.slotAligned
  rw [← c.slot] at loaded1
  have exec1 : (executeSite (.LOAD (0, r 13, r 5, false, 8))).run pre1 = .ok (.Retire_Success ()) mid1 := by
    change (execute_LOAD 0 (r 13) (r 5) false 8).run pre1 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre1 = .ok () pre1 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded1]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run pre1 = _
    rw [signed_word]
    rfl
  have retired1 : (retireFetched executeSite).run q0 = .ok true q1 :=
    retireAt c 0 (by decide) f0 pc0 0x0006b283 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 13, r 5, false, 8)) (decode0 q0 (landing_disabled c f0)) (p.pc + (4 : Address)) exec1
      (by simp [mid1, pre1, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc1 : q1.regs.get? .PC = some (p.pc + (4 : Address)) := by
    simp [q0, q1, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre2 := put q1 .nextPC ((p.pc + (4 : Address)) + 4)
  let mid2 := put pre2 .x6 p.table
  let q2 := put mid2 .PC (p.pc + (8 : Address))
  have preFrame2 := frameStage c f1 ((p.pc + (4 : Address)) + 4)
  have f2 : ProtectedFrame c.footprint p.entry q2 := by
    exact frame_trans preFrame2 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg2_11 : pre2.regs.get? .x11 = some (p.tablePtr) := by
    simp [q0, q1, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, pre2, patchRegs]
  have read2_11 : (rX_bits (r 11)).run pre2 = .ok (p.tablePtr) pre2 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre2 .x11 _ reg2_11]
  have loaded2 := read64 c preFrame2 (r 11) p.tablePtr read2_11
    c.tableScope c.tableLoad c.tableUnmasked c.tableAligned
  rw [← c.table] at loaded2
  have exec2 : (executeSite (.LOAD (0, r 11, r 6, false, 8))).run pre2 = .ok (.Retire_Success ()) mid2 := by
    change (execute_LOAD 0 (r 11) (r 6) false 8).run pre2 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre2 = .ok () pre2 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded2]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run pre2 = _
    rw [signed_word]
    rfl
  have retired2 : (retireFetched executeSite).run q1 = .ok true q2 :=
    retireAt c 4 (by decide) f1 pc1 0x0005b303 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 11, r 6, false, 8)) (decode1 q1 (landing_disabled c f1)) (p.pc + (8 : Address)) exec2
      (by simp [mid2, pre2, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc2 : q2.regs.get? .PC = some (p.pc + (8 : Address)) := by
    simp [q0, q1, q2, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre3 := put q2 .nextPC ((p.pc + (8 : Address)) + 4)
  let mid3 := put pre3 .x6 delta
  let q3 := put mid3 .PC (p.pc + (12 : Address))
  have preFrame3 := frameStage c f2 ((p.pc + (8 : Address)) + 4)
  have f3 : ProtectedFrame c.footprint p.entry q3 := by
    exact frame_trans preFrame3 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg3_5 : pre3.regs.get? .x5 = some (p.slot) := by
    simp [q0, q1, q2, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, pre3, patchRegs]
  have read3_5 : (rX_bits (r 5)).run pre3 = .ok (p.slot) pre3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre3 .x5 _ reg3_5]
  have reg3_6 : pre3.regs.get? .x6 = some (p.table) := by
    simp [q0, q1, q2, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, pre3, patchRegs]
  have read3_6 : (rX_bits (r 6)).run pre3 = .ok (p.table) pre3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre3 .x6 _ reg3_6]
  have exec3 : (executeSite (.RTYPE (r 6, r 5, r 6, .SUB))).run pre3 = .ok (.Retire_Success ()) mid3 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read3_5, read3_6]
    rfl
  have retired3 : (retireFetched executeSite).run q2 = .ok true q3 :=
    retireAt c 8 (by decide) f2 pc2 0x40628333 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 6, r 5, r 6, .SUB)) (decode2 q2 (landing_disabled c f2)) (p.pc + (12 : Address)) exec3
      (by simp [mid3, pre3, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc3 : q3.regs.get? .PC = some (p.pc + (12 : Address)) := by
    simp [q0, q1, q2, q3, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre4 := put q3 .nextPC ((p.pc + (12 : Address)) + 4)
  let mid4 := put pre4 .x5 p.generationPtr
  let q4 := put mid4 .PC (p.pc + (16 : Address))
  have preFrame4 := frameStage c f3 ((p.pc + (12 : Address)) + 4)
  have f4 : ProtectedFrame c.footprint p.entry q4 := by
    exact frame_trans preFrame4 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg4_10 : pre4.regs.get? .x10 = some (p.statePtr) := by
    simp [q0, q1, q2, q3, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, pre4, patchRegs]
  have read4_10 : (rX_bits (r 10)).run pre4 = .ok (p.statePtr) pre4 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre4 .x10 _ reg4_10]
  have reg4_5 : pre4.regs.get? .x5 = some (p.slot) := by
    simp [q0, q1, q2, q3, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, pre4, patchRegs]
  have read4_5 : (rX_bits (r 5)).run pre4 = .ok (p.slot) pre4 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre4 .x5 _ reg4_5]
  have exec4 : (executeSite (.RTYPE (r 5, r 10, r 5, .ADD))).run pre4 = .ok (.Retire_Success ()) mid4 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read4_10, read4_5]
    rfl
  have retired4 : (retireFetched executeSite).run q3 = .ok true q4 :=
    retireAt c 12 (by decide) f3 pc3 0x005502b3 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 5, r 10, r 5, .ADD)) (decode3 q3 (landing_disabled c f3)) (p.pc + (16 : Address)) exec4
      (by simp [mid4, pre4, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc4 : q4.regs.get? .PC = some (p.pc + (16 : Address)) := by
    simp [q0, q1, q2, q3, q4, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre5 := put q4 .nextPC ((p.pc + (16 : Address)) + 4)
  let mid5 := put pre5 .x5 generation
  let q5 := put mid5 .PC (p.pc + (20 : Address))
  have preFrame5 := frameStage c f4 ((p.pc + (16 : Address)) + 4)
  have f5 : ProtectedFrame c.footprint p.entry q5 := by
    exact frame_trans preFrame5 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg5_5 : pre5.regs.get? .x5 = some (p.generationPtr) := by
    simp [q0, q1, q2, q3, q4, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, pre5, patchRegs]
  have read5_5 : (rX_bits (r 5)).run pre5 = .ok (p.generationPtr) pre5 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre5 .x5 _ reg5_5]
  have loaded5 := readGeneration c preFrame5 read5_5
  have exec5 : (executeSite (.LOAD (0, r 5, r 5, true, 4))).run pre5 = .ok (.Retire_Success ()) mid5 := by
    change (execute_LOAD 0 (r 5) (r 5) true 4).run pre5 = _
    have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre5 = .ok () pre5 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded5]
    rfl
  have retired5 : (retireFetched executeSite).run q4 = .ok true q5 :=
    retireAt c 16 (by decide) f4 pc4 0x0002e283 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 5, r 5, true, 4)) (decode4 q4 (landing_disabled c f4)) (p.pc + (20 : Address)) exec5
      (by simp [mid5, pre5, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc5 : q5.regs.get? .PC = some (p.pc + (20 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre6 := put q5 .nextPC ((p.pc + (20 : Address)) + 4)
  let mid6 := put pre6 .x7 p.stride
  let q6 := put mid6 .PC (p.pc + (24 : Address))
  have preFrame6 := frameStage c f5 ((p.pc + (20 : Address)) + 4)
  have f6 : ProtectedFrame c.footprint p.entry q6 := by
    exact frame_trans preFrame6 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg6_12 : pre6.regs.get? .x12 = some (p.stridePtr) := by
    simp [q0, q1, q2, q3, q4, q5, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, pre6, patchRegs]
  have read6_12 : (rX_bits (r 12)).run pre6 = .ok (p.stridePtr) pre6 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre6 .x12 _ reg6_12]
  have loaded6 := read64 c preFrame6 (r 12) p.stridePtr read6_12
    c.strideScope c.strideLoad c.strideUnmasked c.strideAligned
  rw [← c.stride] at loaded6
  have exec6 : (executeSite (.LOAD (0, r 12, r 7, false, 8))).run pre6 = .ok (.Retire_Success ()) mid6 := by
    change (execute_LOAD 0 (r 12) (r 7) false 8).run pre6 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre6 = .ok () pre6 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded6]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run pre6 = _
    rw [signed_word]
    rfl
  have retired6 : (retireFetched executeSite).run q5 = .ok true q6 :=
    retireAt c 20 (by decide) f5 pc5 0x00063383 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 12, r 7, false, 8)) (decode5 q5 (landing_disabled c f5)) (p.pc + (24 : Address)) exec6
      (by simp [mid6, pre6, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc6 : q6.regs.get? .PC = some (p.pc + (24 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre7 := put q6 .nextPC ((p.pc + (24 : Address)) + 4)
  let mid7 := put pre7 .x15 352
  let q7 := put mid7 .PC (p.pc + (28 : Address))
  have preFrame7 := frameStage c f6 ((p.pc + (24 : Address)) + 4)
  have f7 : ProtectedFrame c.footprint p.entry q7 := by
    exact frame_trans preFrame7 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec7 : (executeSite (.ITYPE (352, r 0, r 15, .ADDI))).run pre7 = .ok (.Retire_Success ()) mid7 := by
    rfl
  have retired7 : (retireFetched executeSite).run q6 = .ok true q7 :=
    retireAt c 24 (by decide) f6 pc6 0x16000793 (by decide +kernel) (by decide +kernel)
      (.ITYPE (352, r 0, r 15, .ADDI)) (decode6 q6 (landing_disabled c f6)) (p.pc + (28 : Address)) exec7
      (by simp [mid7, pre7, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc7 : q7.regs.get? .PC = some (p.pc + (28 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre8 := put q7 .nextPC ((p.pc + (28 : Address)) + 4)
  let mid8 := put pre8 .nextPC (p.pc + (44 : Address))
  let q8 := put mid8 .PC (p.pc + (44 : Address))
  have preFrame8 := frameStage c f7 ((p.pc + (28 : Address)) + 4)
  have f8 : ProtectedFrame c.footprint p.entry q8 := by
    exact frame_trans preFrame8 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg8_7 : pre8.regs.get? .x7 = some (p.stride) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, pre8, patchRegs]
  have read8_7 : (rX_bits (r 7)).run pre8 = .ok (p.stride) pre8 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre8 .x7 _ reg8_7]
  have reg8_15 : pre8.regs.get? .x15 = some (352) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, pre8, patchRegs]
  have read8_15 : (rX_bits (r 15)).run pre8 = .ok (352) pre8 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre8 .x15 _ reg8_15]
  have exec8 : (executeSite (.BTYPE (16, r 15, r 7, .BEQ))).run pre8 = .ok (.Retire_Success ()) mid8 := by
    have atPC : pre8.regs.get? .PC = some (p.pc + (28 : Address)) := by
      simpa [pre8, put, Std.ExtDHashMap.get?_insert] using pc7
    have aligned : Sail.BitVec.access ((p.pc + (28 : Address)) + 16) 0 = 0#1 := by
      simpa [BitVec.add_assoc] using evenOffset c 44 (by decide)
    have effect := executeBranch pre8 (p.pc + (28 : Address)) p.stride atPC read8_7 read8_15
      (zca_of_frame preFrame8 c.misa) aligned
    rw [if_pos stridePath] at effect
    change (execute_BTYPE 16 (r 15) (r 7) .BEQ).run pre8 = _
    rw [effect]
    simp only [mid8, BitVec.add_assoc] <;> rfl
  have retired8 : (retireFetched executeSite).run q7 = .ok true q8 :=
    retireAt c 28 (by decide) f7 pc7 0x00f38863 (by decide +kernel) (by decide +kernel)
      (.BTYPE (16, r 15, r 7, .BEQ)) (decode7 q7 (landing_disabled c f7)) (p.pc + (44 : Address)) exec8
      (by simp [mid8, pre8, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc8 : q8.regs.get? .PC = some (p.pc + (44 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre9 := put q8 .nextPC ((p.pc + (44 : Address)) + 4)
  let mid9 := put pre9 .x15 761856
  let q9 := put mid9 .PC (p.pc + (48 : Address))
  have preFrame9 := frameStage c f8 ((p.pc + (44 : Address)) + 4)
  have f9 : ProtectedFrame c.footprint p.entry q9 := by
    exact frame_trans preFrame9 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec9 : (executeSite (.UTYPE (186, r 15, .LUI))).run pre9 = .ok (.Retire_Success ()) mid9 := by
    rfl
  have retired9 : (retireFetched executeSite).run q8 = .ok true q9 :=
    retireAt c 44 (by decide) f8 pc8 0x000ba7b7 (by decide +kernel) (by decide +kernel)
      (.UTYPE (186, r 15, .LUI)) (decode11 q8 (landing_disabled c f8)) (p.pc + (48 : Address)) exec9
      (by simp [mid9, pre9, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc9 : q9.regs.get? .PC = some (p.pc + (48 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre10 := put q9 .nextPC ((p.pc + (48 : Address)) + 4)
  let mid10 := put pre10 .x15 762601
  let q10 := put mid10 .PC (p.pc + (52 : Address))
  have preFrame10 := frameStage c f9 ((p.pc + (48 : Address)) + 4)
  have f10 : ProtectedFrame c.footprint p.entry q10 := by
    exact frame_trans preFrame10 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg10_15 : pre10.regs.get? .x15 = some (761856) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, pre10, patchRegs]
  have read10_15 : (rX_bits (r 15)).run pre10 = .ok (761856) pre10 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre10 .x15 _ reg10_15]
  have exec10 : (executeSite (.ITYPE (745, r 15, r 15, .ADDI))).run pre10 = .ok (.Retire_Success ()) mid10 := by
    simp only [executeSite, execute_ITYPE, run_bind, run_pure, read10_15]
    rfl
  have retired10 : (retireFetched executeSite).run q9 = .ok true q10 :=
    retireAt c 48 (by decide) f9 pc9 0x2e978793 (by decide +kernel) (by decide +kernel)
      (.ITYPE (745, r 15, r 15, .ADDI)) (decode12 q9 (landing_disabled c f9)) (p.pc + (52 : Address)) exec10
      (by simp [mid10, pre10, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc10 : q10.regs.get? .PC = some (p.pc + (52 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre11 := put q10 .nextPC ((p.pc + (52 : Address)) + 4)
  let mid11 := put pre11 .x6 product
  let q11 := put mid11 .PC (p.pc + (56 : Address))
  have preFrame11 := frameStage c f10 ((p.pc + (52 : Address)) + 4)
  have f11 : ProtectedFrame c.footprint p.entry q11 := by
    exact frame_trans preFrame11 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg11_6 : pre11.regs.get? .x6 = some (delta) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, pre11, patchRegs]
  have read11_6 : (rX_bits (r 6)).run pre11 = .ok (delta) pre11 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre11 .x6 _ reg11_6]
  have reg11_15 : pre11.regs.get? .x15 = some (762601) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, pre11, patchRegs]
  have read11_15 : (rX_bits (r 15)).run pre11 = .ok (762601) pre11 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre11 .x15 _ reg11_15]
  have exec11 : (executeSite (.MUL (r 15, r 6, r 6, mulOp))).run pre11 = .ok (.Retire_Success ()) mid11 := by
    simp only [executeSite, execute_MUL, run_bind, read11_6, read11_15, mulOp,
      mul_op.signed_rs1, mul_op.signed_rs2, mul_op.result_part, run_pure]
    erw [lowMul delta 762601]
    rfl
  have retired11 : (retireFetched executeSite).run q10 = .ok true q11 :=
    retireAt c 52 (by decide) f10 pc10 0x02f30333 (by decide +kernel) (by decide +kernel)
      (.MUL (r 15, r 6, r 6, mulOp)) (decode13 q10 (landing_disabled c f10)
      ((f10.1 .misa (by simp [ScratchRegister])).symm.trans c.misa)) (p.pc + (56 : Address)) exec11
      (by simp [mid11, pre11, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc11 : q11.regs.get? .PC = some (p.pc + (56 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre12 := put q11 .nextPC ((p.pc + (56 : Address)) + 4)
  let mid12 := put pre12 .x6 idx
  let q12 := put mid12 .PC (p.pc + (60 : Address))
  have preFrame12 := frameStage c f11 ((p.pc + (56 : Address)) + 4)
  have f12 : ProtectedFrame c.footprint p.entry q12 := by
    exact frame_trans preFrame12 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg12_6 : pre12.regs.get? .x6 = some (product) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, pre12, patchRegs]
  have read12_6 : (rX_bits (r 6)).run pre12 = .ok (product) pre12 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre12 .x6 _ reg12_6]
  have exec12 : (executeSite (.SHIFTIOP (28, r 6, r 6, .SRLI))).run pre12 = .ok (.Retire_Success ()) mid12 := by
    simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, read12_6]
    rfl
  have retired12 : (retireFetched executeSite).run q11 = .ok true q12 :=
    retireAt c 56 (by decide) f11 pc11 0x01c35313 (by decide +kernel) (by decide +kernel)
      (.SHIFTIOP (28, r 6, r 6, .SRLI)) (decode14 q11 (landing_disabled c f11)) (p.pc + (60 : Address)) exec12
      (by simp [mid12, pre12, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc12 : q12.regs.get? .PC = some (p.pc + (60 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre13 := put q12 .nextPC ((p.pc + (60 : Address)) + 4)
  let mid13 := put pre13 .x5 high
  let q13 := put mid13 .PC (p.pc + (64 : Address))
  have preFrame13 := frameStage c f12 ((p.pc + (60 : Address)) + 4)
  have f13 : ProtectedFrame c.footprint p.entry q13 := by
    exact frame_trans preFrame13 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg13_5 : pre13.regs.get? .x5 = some (generation) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, pre13, patchRegs]
  have read13_5 : (rX_bits (r 5)).run pre13 = .ok (generation) pre13 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre13 .x5 _ reg13_5]
  have exec13 : (executeSite (.SHIFTIOP (32, r 5, r 5, .SLLI))).run pre13 = .ok (.Retire_Success ()) mid13 := by
    simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, read13_5]
    rfl
  have retired13 : (retireFetched executeSite).run q12 = .ok true q13 :=
    retireAt c 60 (by decide) f12 pc12 0x02029293 (by decide +kernel) (by decide +kernel)
      (.SHIFTIOP (32, r 5, r 5, .SLLI)) (decode15 q12 (landing_disabled c f12)) (p.pc + (64 : Address)) exec13
      (by simp [mid13, pre13, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc13 : q13.regs.get? .PC = some (p.pc + (64 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre14 := put q13 .nextPC ((p.pc + (64 : Address)) + 4)
  let mid14 := put pre14 .x6 word
  let q14 := put mid14 .PC (p.pc + (68 : Address))
  have preFrame14 := frameStage c f13 ((p.pc + (64 : Address)) + 4)
  have f14 : ProtectedFrame c.footprint p.entry q14 := by
    exact frame_trans preFrame14 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg14_6 : pre14.regs.get? .x6 = some (idx) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, pre14, patchRegs]
  have read14_6 : (rX_bits (r 6)).run pre14 = .ok (idx) pre14 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre14 .x6 _ reg14_6]
  have reg14_5 : pre14.regs.get? .x5 = some (high) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, pre14, patchRegs]
  have read14_5 : (rX_bits (r 5)).run pre14 = .ok (high) pre14 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre14 .x5 _ reg14_5]
  have exec14 : (executeSite (.RTYPE (r 5, r 6, r 6, .OR))).run pre14 = .ok (.Retire_Success ()) mid14 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read14_6, read14_5]
    rfl
  have retired14 : (retireFetched executeSite).run q13 = .ok true q14 :=
    retireAt c 64 (by decide) f13 pc13 0x00536333 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 5, r 6, r 6, .OR)) (decode16 q13 (landing_disabled c f13)) (p.pc + (68 : Address)) exec14
      (by simp [mid14, pre14, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc14 : q14.regs.get? .PC = some (p.pc + (68 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre15 := put q14 .nextPC ((p.pc + (68 : Address)) + 4)
  let mid15 := patchWord pre15 p.physical word
  let q15 := put mid15 .PC (p.pc + (72 : Address))
  have preFrame15 := frameStage c f14 ((p.pc + (68 : Address)) + 4)
  have f15 : ProtectedFrame c.footprint p.entry q15 := by
    exact frame_trans preFrame15 (frame_trans (frame_patchWord _ _ _ _ c.separate) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg15_14 : pre15.regs.get? .x14 = some (p.output) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, mid14, pre14, pre15, patchRegs]
  have reg15_6 : pre15.regs.get? .x6 = some (word) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, mid1, pre1, mid2, pre2, mid3, pre3, mid4, pre4, mid5, pre5, mid6, pre6, mid7, pre7, mid8, pre8, mid9, pre9, mid10, pre10, mid11, pre11, mid12, pre12, mid13, pre13, mid14, pre14, pre15, patchRegs]
  have exec15 : (executeSite (.STORE (0, r 6, r 14, 8))).run pre15 = .ok (.Retire_Success ()) mid15 := by
    have lease := c.wordPlatform.transport c.p.entry pre15 _ _ preFrame15 c.output
    exact store64_mapped pre15 _ _ _ lease c.outputAligned reg15_14 reg15_6
  have retired15 : (retireFetched executeSite).run q14 = .ok true q15 :=
    retireAt c 68 (by decide) f14 pc14 0x00673023 (by decide +kernel) (by decide +kernel)
      (.STORE (0, r 6, r 14, 8)) (decode17 q14 (landing_disabled c f14)) (p.pc + (72 : Address)) exec15
      (by simp [mid15, pre15, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc15 : q15.regs.get? .PC = some (p.pc + (72 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre16 := put q15 .nextPC ((p.pc + (72 : Address)) + 4)
  let mid16 := put pre16 .x10 0
  let q16 := put mid16 .PC (p.pc + (76 : Address))
  have preFrame16 := frameStage c f15 ((p.pc + (72 : Address)) + 4)
  have f16 : ProtectedFrame c.footprint p.entry q16 := by
    exact frame_trans preFrame16 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister])) (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec16 : (executeSite (.ITYPE (0, r 0, r 10, .ADDI))).run pre16 = .ok (.Retire_Success ()) mid16 := by
    rfl
  have retired16 : (retireFetched executeSite).run q15 = .ok true q16 :=
    retireAt c 72 (by decide) f15 pc15 0x00000513 (by decide +kernel) (by decide +kernel)
      (.ITYPE (0, r 0, r 10, .ADDI)) (decode18 q15 (landing_disabled c f15)) (p.pc + (76 : Address)) exec16
      (by simp [mid16, pre16, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc16 : q16.regs.get? .PC = some (p.pc + (76 : Address)) := by
    simp [q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, advance, put, Std.ExtDHashMap.get?_insert, initialState, initialTable, initialSlot, initialStride, initialOutput, patchRegs]
  let pre17 := put q16 .nextPC ((p.pc + (76 : Address)) + 4)
  let mid17 := put pre17 .nextPC (p.target)
  let q17 := put mid17 .PC (p.target)
  have preFrame17 := frameStage c f16 ((p.pc + (76 : Address)) + 4)
  have exec17 : (executeSite (.JALR (0, r 1, r 0))).run pre17 = .ok (.Retire_Success ()) mid17 := by
    have link : pre17.regs.get? .x1 = some p.target :=
      (preFrame17.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
    have atNext : pre17.regs.get? .nextPC = some ((p.pc + (76 : Address)) + 4) := by
      simp [pre17, put, Std.ExtDHashMap.get?_insert]
    exact run_link_return pre17 p.target ((p.pc + (76 : Address)) + 4) link atNext c.targetAligned
      (zca_of_frame preFrame17 c.misa) (landing_disabled c preFrame17)
  have retired17 : (retireFetched executeSite).run q16 = .ok true q17 :=
    retireAt c 76 (by decide) f16 pc16 0x00008067 (by decide +kernel) (by decide +kernel)
      (.JALR (0, r 1, r 0)) (decode19 q16 (landing_disabled c f16)) (p.target) exec17
      (by simp [mid17, pre17, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  let t := State.mk c q17
  have paths : (retireSteps 0).run s.context.p.entry = .ok true q0 ∧
    (retireSteps 1).run s.context.p.entry = .ok true q1 ∧
    (retireSteps 2).run s.context.p.entry = .ok true q2 ∧
    (retireSteps 3).run s.context.p.entry = .ok true q3 ∧
    (retireSteps 4).run s.context.p.entry = .ok true q4 ∧
    (retireSteps 5).run s.context.p.entry = .ok true q5 ∧
    (retireSteps 6).run s.context.p.entry = .ok true q6 ∧
    (retireSteps 7).run s.context.p.entry = .ok true q7 ∧
    (retireSteps 8).run s.context.p.entry = .ok true q8 ∧
    (retireSteps 9).run s.context.p.entry = .ok true q9 ∧
    (retireSteps 10).run s.context.p.entry = .ok true q10 ∧
    (retireSteps 11).run s.context.p.entry = .ok true q11 ∧
    (retireSteps 12).run s.context.p.entry = .ok true q12 ∧
    (retireSteps 13).run s.context.p.entry = .ok true q13 ∧
    (retireSteps 14).run s.context.p.entry = .ok true q14 ∧
    (retireSteps 15).run s.context.p.entry = .ok true q15 ∧
    (retireSteps 16).run s.context.p.entry = .ok true q16 ∧
    (retireSteps 17).run s.context.p.entry = .ok true q17 := by
    simp only [retireSteps, run_bind, show s.context.p.entry = q0 from rfl, retired1, retired2, retired3, retired4, retired5, retired6, retired7, retired8, retired9, retired10, retired11, retired12, retired13, retired14, retired15, retired16, retired17, run_pure, if_true, and_self]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17⟩ := paths
  have run : (retireSteps (steps c)).run s.machine = .ok true t.machine := by
    rw [e.initial]
    simpa only [steps, branch, Bool.false_eq_true, if_false, if_true] using p17
  have atEntry : p.pc = load.actualEntry := e.atEntry
  have initial : s.machine = p.entry := e.initial
  have seen : events s = trace .linuxRV (registered.publicKey load s) := by
    unfold events
    rw [initial]
    have countSteps : steps c = 17 := by simp only [steps, branch, Bool.false_eq_true, if_false, if_true]
    change (List.range (steps c)).map _ = _
    rw [countSteps]
    simp only [show List.range 17 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16] by decide, List.map_cons, List.map_nil]
    simp only [observedReg, p, c]
    simp only [p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16]
    simp [registered, Registered.trace, instructionSites, branch, path, countSteps, atEntry, BitVec.add_assoc,
      pc0, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9, pc10, pc11, pc12, pc13, pc14, pc15, pc16,
      q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7, pre7, q8, mid8, pre8, q9, mid9, pre9, q10, mid10, pre10, q11, mid11, pre11, q12, mid12, pre12, q13, mid13, pre13, q14, mid14, pre14, q15, mid15, pre15, q16, mid16, pre16, q17, mid17, pre17, q0,
      put, Std.ExtDHashMap.get?_insert, patchRegs, initialPC, initialSlot, initialTable, initialStride, initialOutput]
    simp [p, c]
  have mem : t.machine.mem = (patchWord s.machine p.physical (input c).word).mem := by
    rw [e.initial]
    change q17.mem = _
    have eq : q17.mem = (patchWord p.entry p.physical word).mem := rfl
    rw [eq, correct]
  refine ⟨t, ⟨rfl, run, seen.symm⟩, ?_, ?_, ?_⟩
  · refine ⟨mem, ?_, ?_⟩
    · intro addr outside
      change t.machine.mem[addr]? = s.machine.mem[addr]?
      rw [mem]
      exact patchWord_outside _ _ _ _ outside
    · intro i hi
      change t.machine.mem[(p.physical + BitVec.ofNat 64 i).toNat]? = _
      rw [mem]
      exact patchWord_byte _ _ _ _ hi
  · constructor
    · change q17.regs.get? .PC = _
      simp [q17, put, Std.ExtDHashMap.get?_insert, show p.target = load.actualCall + 4 from e.link]
    · intro reg atPC atNext at10 at5 at6 at7 at15
      change q17.regs.get? reg = s.machine.regs.get? reg
      rw [e.initial]
      simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7, pre7, q8, mid8, pre8, q9, mid9, pre9, q10, mid10, pre10, q11, mid11, pre11, q12, mid12, pre12, q13, mid13, pre13, q14, mid14, pre14, q15, mid15, pre15, q16, mid16, pre16, q17, mid17, pre17,
        patchRegs, put, Std.ExtDHashMap.get?_insert, Ne.symm atPC, Ne.symm atNext,
        Ne.symm at10, Ne.symm at5, Ne.symm at6, Ne.symm at7, Ne.symm at15] <;> rfl
  · change q17.regs.get? .x10 = some 0
    simp [q17, mid17, pre17, q16, mid16, put, Std.ExtDHashMap.get?_insert]


private theorem replay (load : Load .linuxRV) (s : State) (e : Entry load s) :
    ∃ t, registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  by_cases stream : (input s.context).stride = 352
  · exact replayStream load s ⟨e.initial, e.atEntry, e.entryAligned, e.layout,
      e.link⟩ stream
  · exact connectionPath load s e stream

theorem linux_equal : LinuxExpected := by
  apply equal_from_fetched
  · exact replay
  · intro load s left right a b h₁ h₂
    cases a with
    | mk ac am =>
      cases b with
      | mk bc bm =>
        cases h₁.1
        cases h₂.1
        cases EStateM.Result.ok.inj (h₁.2.1.symm.trans h₂.2.1) |>.2
        rfl
  · intro load s es t e actual
    obtain ⟨u, proven, _⟩ := replay load s e
    exact actual.2.2.trans proven.2.2.symm
  · intro load s e
    apply Registered.footprint_from_extents
    rw [show (registered.publicKey load s).entry = load.actualEntry from rfl, ← e.atEntry]
    exact s.context.codeExtent

end Quic.Handle.RISCV64

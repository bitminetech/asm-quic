import Expected.QuicConnHandleRV
import Proofs.QuicConnHandleContract
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.ConnHandle.RISCV64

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
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 6) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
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
    (pointer : s.regs.get? .x12 = some address)
    (source : s.regs.get? .x6 = some data) :
    (execute_STORE 0 (r 6) (r 12) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 12)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have rd : (rX_bits (r 6)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok address s at rp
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
    (encdec_backwards 0x39053303).run s = .ok (.LOAD (912, r 10, r 6, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode1 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x40a583b3).run s = .ok (.RTYPE (r 10, r 11, r 7, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x40638333).run s = .ok (.RTYPE (r 6, r 7, r 6, .SUB)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode3 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0005e283).run s = .ok (.LOAD (0, r 11, r 5, true, 4)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0001a7b7).run s = .ok (.UTYPE (26, r 15, .LUI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode5 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01b78793).run s = .ok (.ITYPE (27, r 15, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode6 (s : RAMMachine)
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

private theorem decode7 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x01c35313).run s = .ok (.SHIFTIOP (28, r 6, r 6, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x02029293).run s = .ok (.SHIFTIOP (32, r 5, r 5, .SLLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode9 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00536333).run s = .ok (.RTYPE (r 5, r 6, r 6, .OR)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00663023).run s = .ok (.STORE (0, r 6, r 12, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode11 (s : RAMMachine)
    (landing : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00000513).run s = .ok (.ITYPE (0, r 0, r 10, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, landing, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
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
    (frame : ProtectedFrame c.footprint c.p.entry s) (reg : regidx) (base off : Address)
    (source : (rX_bits reg).run s = .ok base s)
    (scope : c.scope (base + off) 8 (.Load .Data)) (ram : OrdinaryRead c.mapping c.p.entry (base + off) 8 (.Load .Data))
    (unmasked : (transform_effective_address (.Virtaddr (base + off)) (.Load .Data)).run c.p.entry =
      .ok (.Virtaddr (base + off)) c.p.entry) (aligned : (base + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (base + off) 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' := (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user := (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have mem := c.platform.transport _ _ _ _ _ frame.1 frame.2 scope ram
  have unm := c.platform.transformLoad _ _ _ frame.1 unmasked
  have read := registerWordRead reg source (off := off)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using mem)
    (by simpa using aligned)
  simpa using read

private theorem readGeneration (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits (r 11)).run s = .ok c.p.generationPtr s) :
    (vmem_read (r 11) 0 4 (.Load .Data) false false false).run s =
      .ok (.Ok c.p.generation) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' := (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user := (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have mem := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.generationScope c.generationLoad
  have unm := c.platform.transformLoad _ _ _ frame.1 c.generationUnmasked
  have read := registerWidth4Read (r 11) source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using mem)
    (by simpa using c.generationAligned)
  simpa [c.generation] using read

private theorem replay (load : Load .linuxRV) (s : State) (e : Entry load s) :
    ∃ t, registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  let c := s.context
  let p := c.p
  have initialPC : p.entry.regs.get? .PC = some p.pc := c.pc
  have initialState : p.entry.regs.get? .x10 = some p.statePtr := c.stateReg
  have initialSlot : p.entry.regs.get? .x11 = some p.slotPtr := c.slotReg
  have initialOutput : p.entry.regs.get? .x12 = some p.output := c.outputReg
  let slot := p.slotPtr - p.statePtr
  let delta := slot - p.table
  let generation := p.generation.zeroExtend 64
  let product := delta * (106523 : Address)
  let idx := product >>> (28 : Nat)
  let high := generation <<< (32 : Nat)
  let word := idx ||| high
  have correct : word = (input c).word := by
    obtain ⟨layout, _⟩ := e.layout
    unfold word idx high product delta generation
    rw [c.table, c.generation]
    exact packed (input c) layout
  let q0 := p.entry
  have f0 : ProtectedFrame c.footprint p.entry q0 := frame_refl _ _
  have pc0 : q0.regs.get? .PC = some (p.pc + (0 : Address)) := by
    simpa [q0] using initialPC
  let pre1 := put q0 .nextPC ((p.pc + (0 : Address)) + 4)
  let mid1 := put pre1 .x6 p.table
  let q1 := put mid1 .PC (p.pc + (4 : Address))
  have preFrame1 := frameStage c f0 ((p.pc + (0 : Address)) + 4)
  have f1 : ProtectedFrame c.footprint p.entry q1 :=
    frame_trans preFrame1 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg1_10 : pre1.regs.get? .x10 = some (p.statePtr) := by
    simp [q0, pre1, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState, initialOutput,
      CallState.generationPtr]
  have read1_10 : (rX_bits (r 10)).run pre1 = .ok (p.statePtr) pre1 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre1 .x10 _ reg1_10]
  have exec1 : (executeSite (.LOAD (912, r 10, r 6, false, 8))).run pre1 = .ok (.Retire_Success ()) mid1 := by
    have loaded := read64 c preFrame1 (r 10) p.statePtr 912 read1_10
      c.tableScope c.tableLoad c.tableUnmasked c.tableAligned
    change (vmem_read (r 10) 912 8 (.Load .Data) false false false).run pre1 =
      .ok (.Ok (mappedBytes c.mapping p.tablePtr 8)) pre1 at loaded
    rw [← c.table] at loaded
    change (execute_LOAD 912 (r 10) (r 6) false 8).run pre1 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre1 = .ok () pre1 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run pre1 = _
    rw [signed_word]
    rfl
  have retired1 : (retireFetched executeSite).run q0 = .ok true q1 :=
    retireAt c 0 (by decide) f0 pc0 0x39053303 (by decide +kernel) (by decide +kernel)
      (.LOAD (912, r 10, r 6, false, 8)) (decode0 q0 (landing_disabled c f0)) (p.pc + (4 : Address)) exec1
      (by simp [mid1, pre1, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc1 : q1.regs.get? .PC = some (p.pc + (4 : Address)) := by
    simp [q1, put, Std.ExtDHashMap.get?_insert]
  let pre2 := put q1 .nextPC ((p.pc + (4 : Address)) + 4)
  let mid2 := put pre2 .x7 slot
  let q2 := put mid2 .PC (p.pc + (8 : Address))
  have preFrame2 := frameStage c f1 ((p.pc + (4 : Address)) + 4)
  have f2 : ProtectedFrame c.footprint p.entry q2 :=
    frame_trans preFrame2 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg2_10 : pre2.regs.get? .x10 = some (p.statePtr) := by
    simp [q0, q1, mid1, pre1, pre2, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState, initialOutput,
      CallState.generationPtr]
  have read2_10 : (rX_bits (r 10)).run pre2 = .ok (p.statePtr) pre2 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre2 .x10 _ reg2_10]
  have reg2_11 : pre2.regs.get? .x11 = some (p.slotPtr) := by
    simp [q0, q1, mid1, pre1, pre2, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState, initialOutput,
      CallState.generationPtr]
  have read2_11 : (rX_bits (r 11)).run pre2 = .ok (p.slotPtr) pre2 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre2 .x11 _ reg2_11]
  have exec2 : (executeSite (.RTYPE (r 10, r 11, r 7, .SUB))).run pre2 = .ok (.Retire_Success ()) mid2 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read2_10, read2_11]
    rfl
  have retired2 : (retireFetched executeSite).run q1 = .ok true q2 :=
    retireAt c 4 (by decide) f1 pc1 0x40a583b3 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 10, r 11, r 7, .SUB)) (decode1 q1 (landing_disabled c f1)) (p.pc + (8 : Address)) exec2
      (by simp [mid2, pre2, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc2 : q2.regs.get? .PC = some (p.pc + (8 : Address)) := by
    simp [q2, put, Std.ExtDHashMap.get?_insert]
  let pre3 := put q2 .nextPC ((p.pc + (8 : Address)) + 4)
  let mid3 := put pre3 .x6 delta
  let q3 := put mid3 .PC (p.pc + (12 : Address))
  have preFrame3 := frameStage c f2 ((p.pc + (8 : Address)) + 4)
  have f3 : ProtectedFrame c.footprint p.entry q3 :=
    frame_trans preFrame3 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg3_7 : pre3.regs.get? .x7 = some (slot) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, pre3, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState,
      initialOutput, CallState.generationPtr]
  have read3_7 : (rX_bits (r 7)).run pre3 = .ok (slot) pre3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre3 .x7 _ reg3_7]
  have reg3_6 : pre3.regs.get? .x6 = some (p.table) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, pre3, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState,
      initialOutput, CallState.generationPtr]
  have read3_6 : (rX_bits (r 6)).run pre3 = .ok (p.table) pre3 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre3 .x6 _ reg3_6]
  have exec3 : (executeSite (.RTYPE (r 6, r 7, r 6, .SUB))).run pre3 = .ok (.Retire_Success ()) mid3 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read3_7, read3_6]
    rfl
  have retired3 : (retireFetched executeSite).run q2 = .ok true q3 :=
    retireAt c 8 (by decide) f2 pc2 0x40638333 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 6, r 7, r 6, .SUB)) (decode2 q2 (landing_disabled c f2)) (p.pc + (12 : Address)) exec3
      (by simp [mid3, pre3, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc3 : q3.regs.get? .PC = some (p.pc + (12 : Address)) := by
    simp [q3, put, Std.ExtDHashMap.get?_insert]
  let pre4 := put q3 .nextPC ((p.pc + (12 : Address)) + 4)
  let mid4 := put pre4 .x5 generation
  let q4 := put mid4 .PC (p.pc + (16 : Address))
  have preFrame4 := frameStage c f3 ((p.pc + (12 : Address)) + 4)
  have f4 : ProtectedFrame c.footprint p.entry q4 :=
    frame_trans preFrame4 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg4_11 : pre4.regs.get? .x11 = some (p.generationPtr) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, pre4, put, Std.ExtDHashMap.get?_insert, patchRegs,
      initialSlot, initialState, initialOutput, CallState.generationPtr]
  have read4_11 : (rX_bits (r 11)).run pre4 = .ok (p.generationPtr) pre4 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre4 .x11 _ reg4_11]
  have exec4 : (executeSite (.LOAD (0, r 11, r 5, true, 4))).run pre4 = .ok (.Retire_Success ()) mid4 := by
    have loaded := readGeneration c preFrame4 read4_11
    change (execute_LOAD 0 (r 11) (r 5) true 4).run pre4 = _
    have width : ((PreSail.assert (4 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run pre4 = .ok () pre4 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [loaded]
    rfl
  have retired4 : (retireFetched executeSite).run q3 = .ok true q4 :=
    retireAt c 12 (by decide) f3 pc3 0x0005e283 (by decide +kernel) (by decide +kernel)
      (.LOAD (0, r 11, r 5, true, 4)) (decode3 q3 (landing_disabled c f3)) (p.pc + (16 : Address)) exec4
      (by simp [mid4, pre4, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc4 : q4.regs.get? .PC = some (p.pc + (16 : Address)) := by
    simp [q4, put, Std.ExtDHashMap.get?_insert]
  let pre5 := put q4 .nextPC ((p.pc + (16 : Address)) + 4)
  let mid5 := put pre5 .x15 106496
  let q5 := put mid5 .PC (p.pc + (20 : Address))
  have preFrame5 := frameStage c f4 ((p.pc + (16 : Address)) + 4)
  have f5 : ProtectedFrame c.footprint p.entry q5 :=
    frame_trans preFrame5 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec5 : (executeSite (.UTYPE (26, r 15, .LUI))).run pre5 = .ok (.Retire_Success ()) mid5 := by
    rfl
  have retired5 : (retireFetched executeSite).run q4 = .ok true q5 :=
    retireAt c 16 (by decide) f4 pc4 0x0001a7b7 (by decide +kernel) (by decide +kernel)
      (.UTYPE (26, r 15, .LUI)) (decode4 q4 (landing_disabled c f4)) (p.pc + (20 : Address)) exec5
      (by simp [mid5, pre5, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc5 : q5.regs.get? .PC = some (p.pc + (20 : Address)) := by
    simp [q5, put, Std.ExtDHashMap.get?_insert]
  let pre6 := put q5 .nextPC ((p.pc + (20 : Address)) + 4)
  let mid6 := put pre6 .x15 106523
  let q6 := put mid6 .PC (p.pc + (24 : Address))
  have preFrame6 := frameStage c f5 ((p.pc + (20 : Address)) + 4)
  have f6 : ProtectedFrame c.footprint p.entry q6 :=
    frame_trans preFrame6 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg6_15 : pre6.regs.get? .x15 = some (106496) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, pre6, put,
      Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState, initialOutput, CallState.generationPtr]
  have read6_15 : (rX_bits (r 15)).run pre6 = .ok (106496) pre6 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre6 .x15 _ reg6_15]
  have exec6 : (executeSite (.ITYPE (27, r 15, r 15, .ADDI))).run pre6 = .ok (.Retire_Success ()) mid6 := by
    simp only [executeSite, execute_ITYPE, run_bind, run_pure, read6_15]
    rfl
  have retired6 : (retireFetched executeSite).run q5 = .ok true q6 :=
    retireAt c 20 (by decide) f5 pc5 0x01b78793 (by decide +kernel) (by decide +kernel)
      (.ITYPE (27, r 15, r 15, .ADDI)) (decode5 q5 (landing_disabled c f5)) (p.pc + (24 : Address)) exec6
      (by simp [mid6, pre6, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc6 : q6.regs.get? .PC = some (p.pc + (24 : Address)) := by
    simp [q6, put, Std.ExtDHashMap.get?_insert]
  let pre7 := put q6 .nextPC ((p.pc + (24 : Address)) + 4)
  let mid7 := put pre7 .x6 product
  let q7 := put mid7 .PC (p.pc + (28 : Address))
  have preFrame7 := frameStage c f6 ((p.pc + (24 : Address)) + 4)
  have f7 : ProtectedFrame c.footprint p.entry q7 :=
    frame_trans preFrame7 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg7_6 : pre7.regs.get? .x6 = some (delta) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, pre7, put,
      Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState, initialOutput, CallState.generationPtr]
  have read7_6 : (rX_bits (r 6)).run pre7 = .ok (delta) pre7 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre7 .x6 _ reg7_6]
  have reg7_15 : pre7.regs.get? .x15 = some (106523) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, pre7, put,
      Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState, initialOutput, CallState.generationPtr]
  have read7_15 : (rX_bits (r 15)).run pre7 = .ok (106523) pre7 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre7 .x15 _ reg7_15]
  have exec7 : (executeSite (.MUL (r 15, r 6, r 6, mulOp))).run pre7 = .ok (.Retire_Success ()) mid7 := by
    simp only [executeSite, execute_MUL, run_bind, read7_6, read7_15, mulOp,
      mul_op.signed_rs1, mul_op.signed_rs2, mul_op.result_part, run_pure]
    erw [lowMul delta 106523]
    rfl
  have retired7 : (retireFetched executeSite).run q6 = .ok true q7 :=
    retireAt c 24 (by decide) f6 pc6 0x02f30333 (by decide +kernel) (by decide +kernel)
      (.MUL (r 15, r 6, r 6,
        mulOp)) (decode6 q6 (landing_disabled c f6) ((f6.1 .misa (by simp [ScratchRegister])).symm.trans c.misa)) (p.pc + (28 : Address)) exec7
      (by simp [mid7, pre7, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc7 : q7.regs.get? .PC = some (p.pc + (28 : Address)) := by
    simp [q7, put, Std.ExtDHashMap.get?_insert]
  let pre8 := put q7 .nextPC ((p.pc + (28 : Address)) + 4)
  let mid8 := put pre8 .x6 idx
  let q8 := put mid8 .PC (p.pc + (32 : Address))
  have preFrame8 := frameStage c f7 ((p.pc + (28 : Address)) + 4)
  have f8 : ProtectedFrame c.footprint p.entry q8 :=
    frame_trans preFrame8 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg8_6 : pre8.regs.get? .x6 = some (product) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7,
      pre7, pre8, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState, initialOutput, CallState.generationPtr]
  have read8_6 : (rX_bits (r 6)).run pre8 = .ok (product) pre8 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre8 .x6 _ reg8_6]
  have exec8 : (executeSite (.SHIFTIOP (28, r 6, r 6, .SRLI))).run pre8 = .ok (.Retire_Success ()) mid8 := by
    simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, read8_6]
    rfl
  have retired8 : (retireFetched executeSite).run q7 = .ok true q8 :=
    retireAt c 28 (by decide) f7 pc7 0x01c35313 (by decide +kernel) (by decide +kernel)
      (.SHIFTIOP (28, r 6, r 6, .SRLI)) (decode7 q7 (landing_disabled c f7)) (p.pc + (32 : Address)) exec8
      (by simp [mid8, pre8, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc8 : q8.regs.get? .PC = some (p.pc + (32 : Address)) := by
    simp [q8, put, Std.ExtDHashMap.get?_insert]
  let pre9 := put q8 .nextPC ((p.pc + (32 : Address)) + 4)
  let mid9 := put pre9 .x5 high
  let q9 := put mid9 .PC (p.pc + (36 : Address))
  have preFrame9 := frameStage c f8 ((p.pc + (32 : Address)) + 4)
  have f9 : ProtectedFrame c.footprint p.entry q9 :=
    frame_trans preFrame9 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg9_5 : pre9.regs.get? .x5 = some (generation) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7,
      pre7, q8, mid8, pre8, pre9, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState, initialOutput,
      CallState.generationPtr]
  have read9_5 : (rX_bits (r 5)).run pre9 = .ok (generation) pre9 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre9 .x5 _ reg9_5]
  have exec9 : (executeSite (.SHIFTIOP (32, r 5, r 5, .SLLI))).run pre9 = .ok (.Retire_Success ()) mid9 := by
    simp only [executeSite, execute_SHIFTIOP, run_bind, run_pure, read9_5]
    rfl
  have retired9 : (retireFetched executeSite).run q8 = .ok true q9 :=
    retireAt c 32 (by decide) f8 pc8 0x02029293 (by decide +kernel) (by decide +kernel)
      (.SHIFTIOP (32, r 5, r 5, .SLLI)) (decode8 q8 (landing_disabled c f8)) (p.pc + (36 : Address)) exec9
      (by simp [mid9, pre9, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc9 : q9.regs.get? .PC = some (p.pc + (36 : Address)) := by
    simp [q9, put, Std.ExtDHashMap.get?_insert]
  let pre10 := put q9 .nextPC ((p.pc + (36 : Address)) + 4)
  let mid10 := put pre10 .x6 word
  let q10 := put mid10 .PC (p.pc + (40 : Address))
  have preFrame10 := frameStage c f9 ((p.pc + (36 : Address)) + 4)
  have f10 : ProtectedFrame c.footprint p.entry q10 :=
    frame_trans preFrame10 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg10_6 : pre10.regs.get? .x6 = some (idx) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7,
      pre7, q8, mid8, pre8, q9, mid9, pre9, pre10, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState,
      initialOutput, CallState.generationPtr]
  have read10_6 : (rX_bits (r 6)).run pre10 = .ok (idx) pre10 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre10 .x6 _ reg10_6]
  have reg10_5 : pre10.regs.get? .x5 = some (high) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7,
      pre7, q8, mid8, pre8, q9, mid9, pre9, pre10, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState,
      initialOutput, CallState.generationPtr]
  have read10_5 : (rX_bits (r 5)).run pre10 = .ok (high) pre10 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read pre10 .x5 _ reg10_5]
  have exec10 : (executeSite (.RTYPE (r 5, r 6, r 6, .OR))).run pre10 = .ok (.Retire_Success ()) mid10 := by
    simp only [executeSite, execute_RTYPE, run_bind, run_pure, read10_6, read10_5]
    rfl
  have retired10 : (retireFetched executeSite).run q9 = .ok true q10 :=
    retireAt c 36 (by decide) f9 pc9 0x00536333 (by decide +kernel) (by decide +kernel)
      (.RTYPE (r 5, r 6, r 6, .OR)) (decode9 q9 (landing_disabled c f9)) (p.pc + (40 : Address)) exec10
      (by simp [mid10, pre10, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc10 : q10.regs.get? .PC = some (p.pc + (40 : Address)) := by
    simp [q10, put, Std.ExtDHashMap.get?_insert]
  let pre11 := put q10 .nextPC ((p.pc + (40 : Address)) + 4)
  let mid11 := patchWord pre11 p.physical word
  let q11 := put mid11 .PC (p.pc + (44 : Address))
  have preFrame11 := frameStage c f10 ((p.pc + (40 : Address)) + 4)
  have f11 : ProtectedFrame c.footprint p.entry q11 :=
    frame_trans preFrame11 (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have reg11_12 : pre11.regs.get? .x12 = some (p.output) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7,
      pre7, q8, mid8, pre8, q9, mid9, pre9, q10, mid10, pre10, pre11, put, Std.ExtDHashMap.get?_insert, patchRegs,
      initialSlot, initialState, initialOutput, CallState.generationPtr]
  have reg11_6 : pre11.regs.get? .x6 = some (word) := by
    simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7,
      pre7, q8, mid8, pre8, q9, mid9, pre9, q10, mid10, pre10, pre11, put, Std.ExtDHashMap.get?_insert, patchRegs,
      initialSlot, initialState, initialOutput, CallState.generationPtr]
  have exec11 : (executeSite (.STORE (0, r 6, r 12, 8))).run pre11 = .ok (.Retire_Success ()) mid11 := by
    have lease := c.wordPlatform.transport c.p.entry pre11 _ _ preFrame11 c.output
    exact store64_mapped pre11 _ _ _ lease c.outputAligned reg11_12 reg11_6
  have retired11 : (retireFetched executeSite).run q10 = .ok true q11 :=
    retireAt c 40 (by decide) f10 pc10 0x00663023 (by decide +kernel) (by decide +kernel)
      (.STORE (0, r 6, r 12, 8)) (decode10 q10 (landing_disabled c f10)) (p.pc + (44 : Address)) exec11
      (by simp [mid11, pre11, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc11 : q11.regs.get? .PC = some (p.pc + (44 : Address)) := by
    simp [q11, put, Std.ExtDHashMap.get?_insert]
  let pre12 := put q11 .nextPC ((p.pc + (44 : Address)) + 4)
  let mid12 := put pre12 .x10 0
  let q12 := put mid12 .PC (p.pc + (48 : Address))
  have preFrame12 := frameStage c f11 ((p.pc + (44 : Address)) + 4)
  have f12 : ProtectedFrame c.footprint p.entry q12 :=
    frame_trans preFrame12 (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister])))
  have exec12 : (executeSite (.ITYPE (0, r 0, r 10, .ADDI))).run pre12 = .ok (.Retire_Success ()) mid12 := by
    rfl
  have retired12 : (retireFetched executeSite).run q11 = .ok true q12 :=
    retireAt c 44 (by decide) f11 pc11 0x00000513 (by decide +kernel) (by decide +kernel)
      (.ITYPE (0, r 0, r 10, .ADDI)) (decode11 q11 (landing_disabled c f11)) (p.pc + (48 : Address)) exec12
      (by simp [mid12, pre12, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  have pc12 : q12.regs.get? .PC = some (p.pc + (48 : Address)) := by
    simp [q12, put, Std.ExtDHashMap.get?_insert]
  let pre13 := put q12 .nextPC ((p.pc + (48 : Address)) + 4)
  let mid13 := put pre13 .nextPC p.target
  let q13 := put mid13 .PC p.target
  have preFrame13 := frameStage c f12 ((p.pc + (48 : Address)) + 4)
  have exec13 : (executeSite (.JALR (0, r 1, r 0))).run pre13 = .ok (.Retire_Success ()) mid13 := by
    have link : pre13.regs.get? .x1 = some p.target :=
      (preFrame13.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
    have atNext : pre13.regs.get? .nextPC = some ((p.pc + (48 : Address)) + 4) := by
      simp [pre13, put, Std.ExtDHashMap.get?_insert]
    exact run_link_return pre13 p.target ((p.pc + (48 : Address)) + 4) link atNext c.targetAligned
      (zca_of_frame preFrame13 c.misa) (landing_disabled c preFrame13)
  have retired13 : (retireFetched executeSite).run q12 = .ok true q13 :=
    retireAt c 48 (by decide) f12 pc12 0x00008067 (by decide +kernel) (by decide +kernel)
      (.JALR (0, r 1, r 0)) (decode12 q12 (landing_disabled c f12)) p.target exec13
      (by simp [mid13, pre13, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc, patchRegs])
  let t := State.mk c q13
  have paths : (retireSteps 0).run p.entry = .ok true q0 ∧
    (retireSteps 1).run p.entry = .ok true q1 ∧
    (retireSteps 2).run p.entry = .ok true q2 ∧
    (retireSteps 3).run p.entry = .ok true q3 ∧
    (retireSteps 4).run p.entry = .ok true q4 ∧
    (retireSteps 5).run p.entry = .ok true q5 ∧
    (retireSteps 6).run p.entry = .ok true q6 ∧
    (retireSteps 7).run p.entry = .ok true q7 ∧
    (retireSteps 8).run p.entry = .ok true q8 ∧
    (retireSteps 9).run p.entry = .ok true q9 ∧
    (retireSteps 10).run p.entry = .ok true q10 ∧
    (retireSteps 11).run p.entry = .ok true q11 ∧
    (retireSteps 12).run p.entry = .ok true q12 ∧
    (retireSteps 13).run p.entry = .ok true q13 := by
    simp only [retireSteps, run_bind, show p.entry = q0 from rfl, retired1, retired2, retired3, retired4, retired5,
      retired6, retired7, retired8, retired9, retired10, retired11, retired12, retired13, run_pure, if_true, and_self]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13⟩ := paths
  have run : (retireSteps steps).run s.machine = .ok true t.machine := by
    rw [e.initial]
    exact p13
  have atEntry : p.pc = load.actualEntry := e.atEntry
  have initial : s.machine = p.entry := e.initial
  have seen : events s = trace .linuxRV (registered.publicKey load s) := by
    unfold events
    rw [initial]
    simp only [steps, show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide,
      List.map_cons, List.map_nil, observedReg, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12]
    simp [registered, Registered.trace, widths, List.range_succ, atEntry, q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3,
      pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7, pre7, q8, mid8, pre8, q9, mid9, pre9, q10, mid10,
      pre10, q11, mid11, pre11, q12, mid12, pre12, put, Std.ExtDHashMap.get?_insert, patchRegs, initialSlot, initialState,
      initialOutput, initialPC, CallState.tablePtr, CallState.generationPtr]
    exact ⟨rfl, rfl, rfl⟩
  have mem : t.machine.mem = (patchWord s.machine p.physical (input c).word).mem := by
    rw [e.initial]
    change q13.mem = _
    have eq : q13.mem = (patchWord p.entry p.physical word).mem := rfl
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
    · change q13.regs.get? .PC = _
      simp [q13, put, Std.ExtDHashMap.get?_insert, show p.target = load.actualCall + 4 from e.link]
    · intro reg atPC atNext at10 at5 at6 at7 at15
      change q13.regs.get? reg = s.machine.regs.get? reg
      rw [e.initial]
      simp [q0, q1, mid1, pre1, q2, mid2, pre2, q3, mid3, pre3, q4, mid4, pre4, q5, mid5, pre5, q6, mid6, pre6, q7, mid7,
        pre7, q8, mid8, pre8, q9, mid9, pre9, q10, mid10, pre10, q11, mid11, pre11, q12, mid12, pre12, q13, mid13, pre13,
        patchRegs, put, Std.ExtDHashMap.get?_insert,
        Ne.symm atPC, Ne.symm atNext, Ne.symm at10, Ne.symm at5, Ne.symm at6, Ne.symm at7, Ne.symm at15] <;> rfl
  · change q13.regs.get? .x10 = some 0
    simp [q13, mid13, pre13, q12, mid12, put, Std.ExtDHashMap.get?_insert]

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

end Quic.ConnHandle.RISCV64

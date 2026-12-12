import Proofs.QuicConnFindRVFetch
import Proofs.QuicConnFindRVValues
import Proofs.QuicConnFindContract
import Proofs.QuicConnFindReference
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.ConnFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFind.RISCV64 (Encoding encodingBytes mulLow)
open Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 16)).run s = .ok data s)
    (write : (vmem_write (r 13) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 16) (r 13) 8).run s = .ok (.Retire_Success ()) t := by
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
    (pointer : s.regs.get? .x13 = some address)
    (source : s.regs.get? .x16 = some data) :
    (execute_STORE 0 (r 16) (r 13) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 13)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 address pointer]
  have rd : (rX_bits (r 16)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 data source]
  have unm := ram.unmasked
  have writes := Quic.RISCV64.WordRAM.virtualWordWrite ram aligned data
  have access : (vmem_write (r 13) 0 8 data (.Store .Data) false false false).run s =
      .ok (.Ok true) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
    change (rX_bits (.Regidx 13#5)).run s = .ok address s at rp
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

private def jump (s : RAMMachine) (fallthrough destination : Address) : RAMMachine :=
  put (put (put s .nextPC fallthrough) .nextPC destination) .PC destination

private theorem frame_jump (footprint : Nat → Prop) (s : RAMMachine) (fallthrough destination : Address) :
    ProtectedFrame footprint s (jump s fallthrough destination) := by
  unfold jump
  exact frame_trans (frame_put footprint _ .nextPC _ (by simp [ScratchRegister]))
    (frame_trans (frame_put footprint _ .nextPC _ (by simp [ScratchRegister]))
      (frame_put footprint _ .PC _ (by simp [ScratchRegister])))

private theorem code_aligned (base : Word) (align : base.toNat % 4 = 0) (off : Nat)
    (even : off % 2 = 0) : Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  have evenPC : (base + BitVec.ofNat 64 off).toNat % 2 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact halfword_aligned_of_toNat _ evenPC

private theorem read_word (c : Context) {s : RAMMachine} {reg : regidx} {pointer off : Word}
    (frame : ProtectedFrame c.footprint c.p.start s)
    (source : (rX_bits reg).run s = .ok pointer s)
    (grant : ReadGrant c.mapping c.p.start c.accessScope (pointer + off) 8)
    (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_read reg off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (pointer + off) 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 grant.inScope grant.granted
  have unm := c.platform.transformLoad _ _ _ frame.1 grant.unmasked
  exact registerWordRead reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned

private theorem read_byte (c : Context) {s : RAMMachine} {reg : regidx} {pointer off : Word}
    (frame : ProtectedFrame c.footprint c.p.start s)
    (source : (rX_bits reg).run s = .ok pointer s)
    (grant : ReadGrant c.mapping c.p.start c.accessScope (pointer + off) 1)
    (aligned : (pointer + off).toNat % 1 = 0) :
    (vmem_read reg off 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (pointer + off) 1)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 grant.inScope grant.granted
  have unm := c.platform.transformLoad _ _ _ frame.1 grant.unmasked
  exact registerWidth1Read reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned

private theorem read_dword (c : Context) {s : RAMMachine} {reg : regidx} {pointer off : Word}
    (frame : ProtectedFrame c.footprint c.p.start s)
    (source : (rX_bits reg).run s = .ok pointer s)
    (grant : ReadGrant c.mapping c.p.start c.accessScope (pointer + off) 4)
    (aligned : (pointer + off).toNat % 4 = 0) :
    (vmem_read reg off 4 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (pointer + off) 4)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 grant.inScope grant.granted
  have unm := c.platform.transformLoad _ _ _ frame.1 grant.unmasked
  exact registerWidth4Read reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned

private theorem load_length (s : RAMMachine) (word : Word)
    (read : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok word) s) :
    (executeSite (.C_LD (0, .Cregidx 3, .Cregidx 6))).run s =
      .ok (.Retire_Success ()) (put s .x14 word) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  change (execute_LOAD 0 (r 11) (r 14) false 8).run s = _
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  have signed : extend_value (k_n := 64) false word = word := by
    simp [extend_value, sign_extend, Sail.BitVec.signExtend]
  change (wX_bits _ (extend_value false word) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed]
  rfl

private theorem branch_wrong_length (s : RAMMachine) (pc n : Word)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits (r 14)).run s = .ok n s)
    (right : (rX_bits (r 15)).run s = .ok 8#64 s)
    (wrong : n ≠ 8#64) (aligned : Sail.BitVec.access (pc + 128#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeSite (.BTYPE (128, r 15, r 14, .BNE))).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + 128#64)) := by
  have permit := permit_jump s (pc + 128#64) aligned compressed
  change (execute_BTYPE 128 (r 15) (r 14) .BNE).run s = _
  unfold execute_BTYPE
  simp only [run_bind]
  erw [left]
  dsimp only
  erw [right]
  dsimp only
  simp [run_read s .PC pc atPC, sign_extend, Sail.BitVec.signExtend, wrong, permit]

private theorem frame_staged (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.start s) (next : Word) :
    ProtectedFrame c.footprint c.p.start (put s .nextPC next) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem execute_return (c : Context) {s : RAMMachine} (current : Word)
    (frame : ProtectedFrame c.footprint c.p.start s)
    (atPC : s.regs.get? .PC = some current) :
    (retireDecoded executeSite 2 (.C_JR (r 1))).run s =
      .ok true (jump s (current + 2#64) c.p.target) := by
  let staged := put s .nextPC (current + 2#64)
  have stagedFrame := frame_staged c frame (current + 2#64)
  have link : staged.regs.get? .x1 = some c.p.target :=
    (stagedFrame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  exact retire_decoded executeSite 2 (.C_JR (r 1)) current c.p.target atPC
    (run_link_return staged _ _ link (read_put _ _ _) c.targetAligned
      (zca_of_frame stagedFrame c.misa)
      (landing_disabled_of_frame stagedFrame c.misa c.supervisor c.machine c.privilege))
    (read_put _ _ _)

private theorem observed_source {s : RAMMachine} {reg : BitVec 5} {a : Word} {opWidth : Nat}
    {displacement : Word} (source : (rX_bits (r reg)).run s = .ok a s) :
    observeAddress s (r reg) displacement opWidth = some (a + displacement, opWidth) := by
  simp [observeAddress, source]

theorem replay_wrong_length (load : Load .linuxRV) (s : State) (e : Entry load s)
    (wrong : (registered.input s).length ≠ 8#64) :
    ∃ t, registered.fetched load s (trace .linuxRV (key s.context.p s.context.mapping)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  let c := s.context
  let b := c.p.pc
  let lenWord := mappedBytes c.mapping c.p.length 8
  have wrongLen : lenWord ≠ 8#64 := wrong
  let q0 := c.p.start
  let q1 := advance q0 (b + 2#64) .x14 lenWord
  let q2 := advance q1 (b + 4#64) .x15 8#64
  let q3 := jump q2 (b + 8#64) (b + 132#64)
  let q4 := advance q3 (b + 134#64) .x16 0#64
  let q5 := put (patchWord (put q4 .nextPC (b + 138#64)) c.p.physical 0) .PC (b + 138#64)
  let q6 := advance q5 (b + 140#64) .x10 0#64
  let q7 := jump q6 (b + 142#64) c.p.target
  have f0 : ProtectedFrame c.footprint c.p.start q0 := frame_refl _ _
  have f1 : ProtectedFrame c.footprint c.p.start q1 :=
    frame_trans f0 (frame_advance _ _ _ .x14 _ (by simp [ScratchRegister]))
  have f2 : ProtectedFrame c.footprint c.p.start q2 :=
    frame_trans f1 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have f3 : ProtectedFrame c.footprint c.p.start q3 := frame_trans f2 (frame_jump _ _ _ _)
  have f4 : ProtectedFrame c.footprint c.p.start q4 :=
    frame_trans f3 (frame_advance _ _ _ .x16 _ (by simp [ScratchRegister]))
  have f5 : ProtectedFrame c.footprint c.p.start q5 :=
    frame_trans (frame_staged c f4 _) (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ .PC _ (by simp [ScratchRegister])))
  have f6 : ProtectedFrame c.footprint c.p.start q6 :=
    frame_trans f5 (frame_advance _ _ _ .x10 _ (by simp [ScratchRegister]))
  have h0 : q0.regs.get? .PC = some b := c.pc
  have h1 : q1.regs.get? .PC = some (b + 2#64) := read_put _ _ _
  have h2 : q2.regs.get? .PC = some (b + 4#64) := read_put _ _ _
  have h3 : q3.regs.get? .PC = some (b + 132#64) := read_put _ _ _
  have h4 : q4.regs.get? .PC = some (b + 134#64) := read_put _ _ _
  have h5 : q5.regs.get? .PC = some (b + 138#64) := read_put _ _ _
  have h6 : q6.regs.get? .PC = some (b + 140#64) := read_put _ _ _
  have h7 : q7.regs.get? .PC = some c.p.target := read_put _ _ _
  have align (off : Nat) (even : off % 2 = 0) :
      Sail.BitVec.access (b + BitVec.ofNat 64 off) 0 = 0#1 := code_aligned _ e.entryAligned _ even
  have separate (off : Nat) (hi : off < 142) : b + BitVec.ofNat 64 off ≠ c.p.target :=
    (c.returnSeparate _ hi).symm
  have ar (i j : Nat) : (b + BitVec.ofNat 64 i) + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (i+j) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  have source0 : (rX_bits (r 11#5)).run q0 = .ok c.p.length q0 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q0 .x11 _ c.lengthReg]
  have step0 : (retireDecoded executeSite 2 (.C_LD (0, .Cregidx 3, .Cregidx 6))).run q0 =
      .ok true q1 := by
    let staged := put q0 .nextPC (b + 2#64)
    have known : staged.regs.get? .x11 = some c.p.length := by
      simpa only [staged, read_put_other _ .nextPC .x11 _ (by decide)] using c.lengthReg
    have source : (rX_bits (r 11)).run staged = .ok c.p.length staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x11 _ known]
    have read := read_word c (frame_staged c f0 _) source (off := 0)
      (by simpa using c.lengthLoad) (by simpa using e.layout.lengthAligned)
    exact retire_decoded executeSite 2 _ b (b + 2#64) h0
      (load_length staged lenWord (by simpa [lenWord] using read))
      (read_put_other _ .x14 .nextPC _ (by decide) |>.trans (read_put _ _ _))
  have step1 : (retireDecoded executeSite 2 (.C_LI (8, r 15))).run q1 = .ok true q2 := by
    have step := retire_decoded executeSite 2 (.C_LI (8, r 15)) (b + 2#64) (b + 4#64) h1
      (after := put (put q1 .nextPC (b + 2#64 + 2#64)) .x15 8#64)
      (by rfl) (by simp [put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc])
    simpa [q2, advance, BitVec.add_assoc] using step
  have step2 : (retireDecoded executeSite 4 (.BTYPE (128, r 15, r 14, .BNE))).run q2 =
      .ok true q3 := by
    let staged := put q2 .nextPC (b + 4#64 + 4#64)
    have atPC : staged.regs.get? .PC = some (b + 4#64) := by
      simpa only [staged, read_put_other _ .nextPC .PC _ (by decide)] using h2
    have known14 : staged.regs.get? .x14 = some lenWord := by
      simp [staged, q2, q1, advance, put, Std.ExtDHashMap.get?_insert]
    have known15 : staged.regs.get? .x15 = some 8#64 := by
      simp [staged, q2, q1, advance, put, Std.ExtDHashMap.get?_insert]
    have left : (rX_bits (r 14)).run staged = .ok lenWord staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x14 _ known14]
    have right : (rX_bits (r 15)).run staged = .ok 8#64 staged := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ known15]
    have aligned : Sail.BitVec.access ((b + 4#64) + 128#64) 0 = 0#1 := by
      simpa only [BitVec.add_assoc] using align 132 (by decide)
    have effect := branch_wrong_length staged _ _ atPC left right wrongLen aligned
      (zca_of_frame (frame_staged c f2 _) c.misa)
    have step := retire_decoded executeSite 4 (.BTYPE (128, r 15, r 14, .BNE))
      (b + 4#64) (b + 132#64) h2 effect (by simp [put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc])
    simpa [q3, jump, staged, BitVec.add_assoc] using step
  have step3 : (retireDecoded executeSite 2 (.C_LI (0, r 16))).run q3 = .ok true q4 := by
    have step := retire_decoded executeSite 2 (.C_LI (0, r 16)) (b + 132#64) (b + 134#64) h3
      (after := put (put q3 .nextPC (b + 132#64 + 2#64)) .x16 0#64)
      (by rfl) (by simp [put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc])
    simpa [q4, advance, BitVec.add_assoc] using step
  have outBefore : q4.regs.get? .x13 = some c.p.output := by
    simp [q4, q3, q2, q1, q0, put, jump, advance, Std.ExtDHashMap.get?_insert, c.outputReg]
  have outSource : (rX_bits (r 13#5)).run q4 = .ok c.p.output q4 := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q4 .x13 _ outBefore]
  have step4 : (retireDecoded executeSite 4 (.STORE (0, r 16, r 13, 8))).run q4 = .ok true q5 := by
    let staged := put q4 .nextPC (b + 134#64 + 4#64)
    have pointer : staged.regs.get? .x13 = some c.p.output := by
      simpa only [staged, read_put_other _ .nextPC .x13 _ (by decide)] using outBefore
    have source : staged.regs.get? .x16 = some 0#64 := by
      simp [staged, q4, advance, put, Std.ExtDHashMap.get?_insert]
    have lease := c.wordPlatform.transport c.p.start staged c.p.output c.p.physical
      (frame_staged c f4 (b + 134#64 + 4#64)) c.output
    have step := retire_decoded executeSite 4 (.STORE (0, r 16, r 13, 8))
      (b + 134#64) (b + 138#64) h4
      (store64_mapped staged _ _ _ lease e.layout.outputAligned pointer source)
      (by simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
        staged, put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc])
    simpa [q5, staged, BitVec.add_assoc] using step
  have step5 : (retireDecoded executeSite 2 (.C_LI (0, r 10))).run q5 = .ok true q6 := by
    have step := retire_decoded executeSite 2 (.C_LI (0, r 10)) (b + 138#64) (b + 140#64) h5
      (after := put (put q5 .nextPC (b + 138#64 + 2#64)) .x10 0#64)
      (by rfl) (by simp [put, Std.ExtDHashMap.get?_insert, BitVec.add_assoc])
    simpa [q6, advance, BitVec.add_assoc] using step
  have step6 : (retireDecoded executeSite 2 (.C_JR (r 1))).run q6 = .ok true q7 := by
    simpa [q7, BitVec.add_assoc] using execute_return c _ f6 h6
  have answer : (registered.input s).answer = 0 := by rw [answer_eq]; simp [wrong]
  have schedule : reached .linuxRV (key c.p c.mapping) =
      [(0,2),(2,2),(4,4),(132,2),(134,4),(138,2),(140,2)] := by
    have len : (key c.p c.mapping).lengthValue ≠ 8#64 := wrong
    simp [reached, sites, missAt, path, len]
  let final : State := ⟨c, q7⟩
  refine ⟨final, ?_, ?_, ?_, ?_⟩
  · change final.context = s.context ∧ Fetched c.p.target s.machine _ q7
    refine ⟨rfl, ?_⟩
    rw [e.initial]
    change Fetched c.p.target q0 (trace .linuxRV (key c.p c.mapping)) q7
    simp only [trace, schedule, List.map_cons, List.map_nil]
    refine fetchedAt c f0 (row := instructionSites[0]) (List.getElem_mem (by decide))
      (by simpa [instructionSites, b] using h0) (separate 0 (by decide)) (align 0 (by decide)) ?_ step0 ?_
    · simp [observe, instructionSites, expanded, key, publicView, data, b, observeAddress, source0]
    refine fetchedAt c f1 (row := instructionSites[1]) (List.getElem_mem (by decide))
      h1 (separate 2 (by decide)) (align 2 (by decide)) ?_ step1 ?_
    · rfl
    refine fetchedAt c f2 (row := instructionSites[2]) (List.getElem_mem (by decide))
      h2 (separate 4 (by decide)) (align 4 (by decide)) ?_ step2 ?_
    · rfl
    refine fetchedAt c f3 (row := instructionSites[41]) (List.getElem_mem (by decide))
      h3 (separate 132 (by decide)) (align 132 (by decide)) ?_ step3 ?_
    · rfl
    refine fetchedAt c f4 (row := instructionSites[42]) (List.getElem_mem (by decide))
      h4 (separate 134 (by decide)) (align 134 (by decide)) ?_ step4 ?_
    · simp [observe, instructionSites, key, publicView, data, b, observeAddress, outSource]
    refine fetchedAt c f5 (row := instructionSites[43]) (List.getElem_mem (by decide))
      h5 (separate 138 (by decide)) (align 138 (by decide)) ?_ step5 ?_
    · rfl
    refine fetchedAt c f6 (row := instructionSites[44]) (List.getElem_mem (by decide))
      h6 (separate 140 (by decide)) (align 140 (by decide)) ?_ step6 ?_
    · rfl
    exact .done _ h7
  · simp only [Machine.Output, registered] at answer ⊢
    rw [answer, e.initial]
    refine ⟨rfl, ?_, ?_⟩
    · intro addr apart
      exact patchWord_outside c.p.start c.p.physical 0 addr apart
    · intro i hi
      exact patchWord_byte c.p.start c.p.physical 0 i hi
  · change q7.regs.get? .PC = some (load.actualCall + 4) ∧ _
    rw [h7, ← e.link]
    refine ⟨rfl, ?_⟩
    intro reg pc next reg10 reg5 reg6 reg14 reg15 reg16 reg17
    change q7.regs.get? reg = s.machine.regs.get? reg
    rw [e.initial]
    simp [q7, q6, q5, q4, q3, q2, q1, q0, jump, advance, patchWord, patchRAM, put,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide, Std.ExtDHashMap.get?_insert,
      Ne.symm pc, Ne.symm next, Ne.symm reg10, Ne.symm reg14, Ne.symm reg15, Ne.symm reg16, c]
  · change q7.regs.get? .x10 = some 0#64
    simp [q7, q6, jump, advance, put, Std.ExtDHashMap.get?_insert]

private theorem execute_load (s t : RAMMachine) (width : Nat) (off : BitVec 12)
    (src dst : regidx) (unsigned : Bool) (data : BitVec (8 * width))
    (supported : width ≤ 8)
    (read : (vmem_read src (sign_extend (m := 64) off) width
      (.Load .Data) false false false).run s = .ok (.Ok data) s)
    (write : (wX_bits dst (extend_value unsigned data)).run s = .ok () t) :
    (execute_LOAD off src dst unsigned width).run s = .ok (.Retire_Success ()) t := by
  have test : (width ≤b LeanRV64D.Functions.xlen_bytes) = true := by
    simpa [LeanRV64D.Functions.xlen_bytes] using supported
  have assertWidth : ((PreSail.assert (width ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
    simp [test, PreSail.assert]
  simp only [execute_LOAD, run_bind, assertWidth]
  erw [read]
  change (wX_bits dst (extend_value unsigned data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  simp only [run_bind, write, run_pure]
  rfl

private theorem write_unsigned_byte14 (s : RAMMachine) (v : BitVec 8) :
    (wX_bits (r 14) (zero_extend (m := 64) v)).run s =
      .ok () (put s .x14 (v.setWidth 64)) := rfl

private theorem execute_shift_three (s : RAMMachine) (v : Word)
    (value : (rX_bits (r 16)).run s = .ok v s) :
    (execute_SHIFTIOP 3 (r 16) (r 16) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x16 (v <<< (3 : Nat))) := by
  simp only [execute_SHIFTIOP, run_bind, value, run_pure]
  rfl

private theorem signed_word (data : BitVec 64) : extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem retire_reg (s : RAMMachine) (instr : instruction) (pc : Word) (width : Nat)
    (atPC : s.regs.get? .PC = some pc) (reg : Register) (value : RegisterType reg)
    (different : .nextPC ≠ reg)
    (effect : (executeSite instr).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + BitVec.ofNat 64 width)) reg value)) :
    (retireDecoded executeSite width instr).run s =
      .ok true (advance s (pc + BitVec.ofNat 64 width) reg value) := by
  apply retire_decoded executeSite _ _ _ _ atPC effect
  rw [read_put_other _ _ _ _ different]
  exact read_put _ _ _

private theorem retire_fallthrough (s : RAMMachine) (instr : instruction) (pc : Word) (width : Nat)
    (atPC : s.regs.get? .PC = some pc)
    (effect : (executeSite instr).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) (put s .nextPC (pc + BitVec.ofNat 64 width))) :
    (retireDecoded executeSite width instr).run s =
      .ok true (put (put s .nextPC (pc + BitVec.ofNat 64 width)) .PC (pc + BitVec.ofNat 64 width)) := by
  exact retire_decoded executeSite _ _ _ _ atPC effect (read_put _ _ _)

private theorem retire_jump (s : RAMMachine) (instr : instruction) (pc dest : Word) (width : Nat)
    (atPC : s.regs.get? .PC = some pc)
    (effect : (executeSite instr).run (put s .nextPC (pc + BitVec.ofNat 64 width)) =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + BitVec.ofNat 64 width)) .nextPC dest)) :
    (retireDecoded executeSite width instr).run s =
      .ok true (jump s (pc + BitVec.ofNat 64 width) dest) :=
  retire_decoded executeSite _ _ _ _ atPC effect (read_put _ _ _)

private def condition (op : bop) (a b : Word) : Bool :=
  match op with
  | .BEQ => a == b
  | .BNE => a != b
  | .BGEU => decide (b.toNat ≤ a.toNat)
  | _ => false

private theorem execute_branch (s : RAMMachine) (instr : instruction) (pc : Word)
    (imm : BitVec 13) (src dst : regidx) (op : bop)
    (mapped : executeSite instr = execute_BTYPE imm src dst op)
    (selector : op = .BEQ ∨ op = .BNE ∨ op = .BGEU)
    (a b : Word) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits dst).run s = .ok a s)
    (right : (rX_bits src).run s = .ok b s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeSite instr).run s = .ok (.Retire_Success ())
      (if condition op a b then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  rw [mapped]
  have permit := permit_jump s _ aligned compressed
  rcases selector with rfl | rfl | rfl <;>
    simp only [execute_BTYPE, run_bind] <;>
    erw [left] <;> dsimp only <;> erw [right] <;> dsimp only <;>
    simp [condition, run_pure, run_read s .PC pc atPC, permit, RETIRE_SUCCESS, zopz0zKzJ_u,
      Sail.BitVec.toNatInt] <;>
    split <;> simp [run_bind, run_pure, run_read s .PC pc atPC, permit]

private theorem execute_j (s : RAMMachine) (pc : Word) (next : Word)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (pc + 4#64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeSite (.C_J 2)).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + 4#64)) := by
  change (execute_JAL 4#21 (r 0)).run s = _
  have permitted := permit_jump s (pc + 4#64) aligned compressed
  simp [execute_JAL, run_bind, run_pure, run_read s .PC pc atPC, run_read s .nextPC next atNext,
    permitted, RETIRE_SUCCESS, get_arch_pc, get_next_pc, sign_extend, Sail.BitVec.signExtend]
  rfl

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

private theorem lowMul (v : Address) :
    mult_to_bits_half .Signed .Signed v (315 : Address) .Low = v * 315 := by
  change ((BitVec.ofInt 129 (v.toInt * (315 : Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private def flow (s : RAMMachine) (next : Word) : RAMMachine :=
  put (put s .nextPC next) .PC next

private theorem frame_flow (footprint : Nat → Prop) (s : RAMMachine) (next : Word) :
    ProtectedFrame footprint s (flow s next) :=
  frame_trans (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))
    (frame_put _ _ .PC _ (by simp [ScratchRegister]))

private def traceAt (c : Context) (offset : Nat) : Registered.TraceEvent :=
  let d := data .linuxRV (key c.p c.mapping) offset
  (c.p.pc + BitVec.ofNat 64 offset, d.1, d.2)

private theorem exit_replay (load : Load .linuxRV) (s : State) (e : Entry load s)
    (q : RAMMachine) (value : Word)
    (qpc : q.regs.get? .PC = some (s.context.p.pc + 134#64))
    (frame : ProtectedFrame s.context.footprint s.context.p.start q)
    (sameMem : q.mem = s.machine.mem)
    (kept : ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
      reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
      q.regs.get? reg = s.machine.regs.get? reg)
    (pointer : q.regs.get? .x13 = some s.context.p.output)
    (store : q.regs.get? .x16 = some value)
    (result : (registered.input s).answer = value) :
    ∃ t, Fetched s.context.p.target q
      [traceAt s.context 134, traceAt s.context 138, traceAt s.context 140] t.machine ∧
      t.context = s.context ∧ registered.Output s t ∧ registered.returned load s t ∧
      registered.status t = some 0 := by
  let c := s.context
  let b := c.p.pc
  let staged := put q .nextPC (b + 138#64)
  let written := patchWord staged c.p.physical value
  let q1 := put written .PC (b + 138#64)
  let q2 := advance q1 (b + 140#64) .x10 0#64
  let q3 := jump q2 (b + 142#64) c.p.target
  let final : State := ⟨c, q3⟩
  have known : staged.regs.get? .x13 = some c.p.output := by
    simpa only [c, staged, read_put_other _ .nextPC .x13 _ (by decide)] using pointer
  have source : staged.regs.get? .x16 = some value := by
    simpa only [staged, read_put_other _ .nextPC .x16 _ (by decide)] using store
  have seen : (rX_bits (r 13#5)).run q = .ok c.p.output q := by
    simp [c, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q .x13 _ pointer]
  have framed := frame_staged c frame (b + 138#64)
  have lease := c.wordPlatform.transport c.p.start staged c.p.output c.p.physical framed c.output
  have f1 : ProtectedFrame c.footprint c.p.start q1 :=
    frame_trans framed (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ .PC _ (by simp [ScratchRegister])))
  have f2 : ProtectedFrame c.footprint c.p.start q2 :=
    frame_trans f1 (frame_advance _ _ _ .x10 _ (by simp [ScratchRegister]))
  have h1 : q1.regs.get? .PC = some (b + 138#64) := read_put _ _ _
  have h2 : q2.regs.get? .PC = some (b + 140#64) := read_put _ _ _
  have h3 : q3.regs.get? .PC = some c.p.target := read_put _ _ _
  have step0 : (retireDecoded executeSite 4 (.STORE (0, r 16, r 13, 8))).run q = .ok true q1 := by
    have step := retire_decoded executeSite 4 (.STORE (0, r 16, r 13, 8)) (b + 134#64) (b + 138#64)
      qpc (after := written) (by
        simpa [staged, BitVec.add_assoc] using
          store64_mapped staged _ _ _ lease e.layout.outputAligned known source)
      (by simp [written, patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
        staged, put, Std.ExtDHashMap.get?_insert])
    exact step
  have step1 : (retireDecoded executeSite 2 (.C_LI (0, r 10))).run q1 = .ok true q2 := by
    have step := retire_reg q1 (.C_LI (0, r 10)) (b + 138#64) 2 h1 .x10 0#64
      (by decide) (by rfl)
    simpa [q2, BitVec.add_assoc] using step
  have step2 : (retireDecoded executeSite 2 (.C_JR (r 1))).run q2 = .ok true q3 := by
    simpa [q3, BitVec.add_assoc] using execute_return c _ f2 h2
  have align (off : Nat) (even : off % 2 = 0) :
      Sail.BitVec.access (b + BitVec.ofNat 64 off) 0 = 0#1 := code_aligned _ e.entryAligned _ even
  have sep (off : Nat) (hi : off < 142) : b + BitVec.ofNat 64 off ≠ c.p.target :=
    (c.returnSeparate _ hi).symm
  refine ⟨final, ?_, rfl, ?_, ?_, ?_⟩
  · change Fetched c.p.target q _ q3
    refine fetchedAt c frame (row := instructionSites[42]) (List.getElem_mem (by decide))
      qpc (sep 134 (by decide)) (align 134 (by decide)) ?_ step0 ?_
    · simp [traceAt, observe, instructionSites, key, publicView, data, b, observeAddress, seen, c]
    refine fetchedAt c f1 (row := instructionSites[43]) (List.getElem_mem (by decide))
      h1 (sep 138 (by decide)) (align 138 (by decide)) rfl step1 ?_
    exact fetchedAt c f2 (row := instructionSites[44]) (List.getElem_mem (by decide))
      h2 (sep 140 (by decide)) (align 140 (by decide)) rfl step2 (.done _ h3)
  · simp only [Machine.Output, registered] at result ⊢
    rw [result]
    have finalMem : q3.mem = (patchWord s.machine c.p.physical value).mem := by
      simp [q3, q2, q1, written, staged, jump, advance, patchWord, patchRAM, put,
        show List.range 8 = [0,1,2,3,4,5,6,7] by decide, sameMem]
    refine ⟨finalMem, ?_, ?_⟩
    · intro addr outside
      change q3.mem[addr]? = s.machine.mem[addr]?
      rw [finalMem]
      exact patchWord_outside s.machine c.p.physical value addr outside
    · intro i hi
      change q3.mem[(c.p.physical + BitVec.ofNat 64 i).toNat]? = _
      rw [finalMem]
      exact patchWord_byte s.machine c.p.physical value i hi
  · change q3.regs.get? .PC = some (load.actualCall + 4) ∧ _
    rw [h3, ← e.link]
    refine ⟨rfl, ?_⟩
    intro reg pc next r10 r5 r6 r14 r15 r16 r17
    change q3.regs.get? reg = s.machine.regs.get? reg
    simpa [q3, q2, q1, written, staged, jump, advance, patchWord, patchRAM, put,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide, Std.ExtDHashMap.get?_insert,
      Ne.symm pc, Ne.symm next, Ne.symm r10] using kept reg pc next r10 r5 r6 r14 r15 r16 r17
  · change q3.regs.get? .x10 = some 0#64
    simp [q3, q2, jump, advance, put, Std.ExtDHashMap.get?_insert]

private theorem word_address_align (base offset : Word) (baseAligned : base.toNat % 8 = 0)
    (offsetAligned : offset.toNat % 8 = 0) :
    (base + offset).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add]
  omega

set_option maxHeartbeats 60000000 in
private theorem replay_valid_length (load : Load .linuxRV) (s : State) (e : Entry load s)
    (length8 : (registered.input s).length = 8#64) :
    ∃ t, registered.fetched load s (trace .linuxRV (key s.context.p s.context.mapping)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  let c := s.context
  let b := c.p.pc
  let m := c.mapping
  let cid := c.p.cid
  let node := c.p.node
  let n := mappedBytes m c.p.length 8
  let count := mappedBytes m (node + 920#64) 8
  let table := mappedBytes m (node + 912#64) 8
  let idx := wireIndex m cid
  let off := (idx * 315#64 <<< (3 : Nat)) + table
  let slot := node + off
  let used := mappedBytes m (slot + 4#64) 4
  let peer := mappedBytes m (slot + 96#64) 8
  let phase := mappedBytes m (slot + 8#64) 8
  let low := (wordByte m cid 0)
  let high := (wordByte m cid 1)
  let whole := mappedBytes m cid 8
  have packed : (upperWire m cid 5 <<< (16 : Nat)) ||| idx = whole := wire_word m cid
  have clen : n = 8#64 := length8
  have inputLen : (input c.p m).length = n := rfl
  have inputCount : (input c.p m).count = count := rfl
  have inputCid : (input c.p m).cid = whole := by
    change (if n = 8#64 then whole else 0) = whole
    simp [clen]
  have inputIndex : (input c.p m).index = idx.toNat := by
    rw [Inputs.index, inputCid, index_eq, show idx = ((mappedBytes m cid 8).setWidth 16).setWidth 64 from wire_index m cid]
    have h := ((mappedBytes m cid 8).setWidth 16).isLt
    simp [whole, BitVec.toNat_setWidth]
    omega
  have offEq : off = BitVec.ofNat 64 (ConnAt.slotOffset table.toNat idx.toNat) := by
    unfold off
    simp only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc]
    simp [ConnAt.slotOffset, ConnAt.stride, BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.add_comm]
  have inputOff : (input c.p m).offset = off := by
    rw [offEq, Inputs.offset, inputIndex]
    rfl
  have selected (h : idx.toNat < count.toNat) :
      (input c.p m).slot = ⟨used, cidBytes peer, phase⟩ := by
    unfold Inputs.slot
    rw [inputIndex]
    change (if idx.toNat < count.toNat then (⟨_, _, _⟩ : Slot) else _) = _
    rw [if_pos h]
    simp only [slot, offEq, used, peer, phase]
    rfl
  have sameBytes : cidBytes peer = cidBytes whole ↔ peer = whole :=
    ⟨fun h => cidBytes_injective h, congrArg _⟩
  have header : ConnAt.tableOffset ≤ size c.p m := e.layout.headerFits
  have countRead : ReadGrant m c.p.start c.accessScope (node + 920#64) 8 :=
    c.nodeLoad 920 8 (Or.inr rfl) (by decide) (by change ConnAt.tableOffset ≤ size c.p c.mapping at header; simp [ConnAt.tableOffset] at header; omega)
  have tableRead : ReadGrant m c.p.start c.accessScope (node + 912#64) 8 :=
    c.nodeLoad 912 8 (Or.inr rfl) (by decide) (by change ConnAt.tableOffset ≤ size c.p c.mapping at header; simp [ConnAt.tableOffset] at header; omega)
  have slotRead (h : idx.toNat < count.toNat) (i width : Nat) (word : width = 4 ∨ width = 8)
      (aligned : i % width = 0) (fits : i + width ≤ 104) :
      ReadGrant m c.p.start c.accessScope (slot + BitVec.ofNat 64 i) width := by
    have room : ConnAt.tableOffset + count.toNat * ConnAt.stride ≤ size c.p m := e.layout.tableFits
    have pos : table.toNat = ConnAt.tableOffset := c.tablePosition
    have within : ConnAt.slotOffset table.toNat idx.toNat + i + width ≤ size c.p m := by
      simp [ConnAt.slotOffset, ConnAt.stride, pos] at room ⊢
      omega
    have position : ConnAt.slotOffset table.toNat idx.toNat % width = 0 := by
      rcases word with rfl | rfl <;>
        simp [ConnAt.slotOffset, ConnAt.stride, ConnAt.tableOffset, pos] <;> omega
    simpa only [slot, offEq, BitVec.ofNat_add, BitVec.add_assoc] using
      c.nodeLoad (ConnAt.slotOffset table.toNat idx.toNat + i) width word
        (by rw [Nat.add_mod, aligned, position]; simp) within
  have slotAligned : slot.toNat % 8 = 0 := by
    have pos : table.toNat = ConnAt.tableOffset := c.tablePosition
    apply word_address_align _ _ e.layout.nodeAligned
    rw [offEq, BitVec.toNat_ofNat]
    simp [ConnAt.slotOffset, ConnAt.stride, ConnAt.tableOffset, pos]
    omega
  have aligned (i : Nat) (hi : i % 2 = 0) :
      Sail.BitVec.access (b + BitVec.ofNat 64 i) 0 = 0#1 := code_aligned _ e.entryAligned _ hi
  have separate (i : Nat) (hi : i < 142) : b + BitVec.ofNat 64 i ≠ c.p.target :=
    (c.returnSeparate i hi).symm
  let q0 := c.p.start
  have qpc0 : q0.regs.get? .PC = some (b + 0#64) := by simpa using c.pc
  have fr0 : ProtectedFrame c.footprint c.p.start q0 := frame_refl _ _
  let q1 := advance q0 (b + 2#64) .x14 n
  have fr1 : ProtectedFrame c.footprint c.p.start q1 :=
    frame_trans fr0 (frame_advance _ _ _ .x14 _ (by simp [ScratchRegister]))
  have qpc1 : q1.regs.get? .PC = some (b + 2#64) := read_put _ _ _
  have step0 : (retireDecoded executeSite 2 (instructionSites[0].2.2)).run q0 = .ok true q1 := by
    have nextPC : b + 0#64 + BitVec.ofNat 64 2 = b + 2#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q0 (instructionSites[0].2.2) (b + 0#64) 2 qpc0 .x14 n
      (by decide)
    let stage := put q0 .nextPC (b + 2#64)
    have effect : (executeSite (instructionSites[0].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x14 n) := by
      have regpointer : stage.regs.get? .x11 = some c.p.length := by
        simp [stage, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 11#5)).run stage = .ok c.p.length stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x11 _ regpointer]
      have frame := frame_staged c fr0 (b + 2#64)
      have data := read_word c frame pointer (off := 0) (by simpa [cid, node] using c.lengthLoad) (by simpa using e.layout.lengthAligned)
      change (execute_LOAD 0 (r 11) (r 14) false 8).run stage = _
      apply execute_load stage _ 8 0 (r 11) (r 14) false _ (by decide)
      · simpa using data
      · rw [signed_word]
        rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q1, nextPC] using step ready
  have edge0 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q1 events u) :
      Fetched c.p.target q0 (traceAt c 0 :: events) u := by
    refine fetchedAt c fr0 (row := instructionSites[0]) (List.getElem_mem (by decide))
      qpc0 (separate 0 (by decide)) (aligned 0 (by decide)) ?_ step0 tail
    have regseen : q0.regs.get? .x11 = some c.p.length := by
      simp [q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 11#5)).run q0 = .ok c.p.length q0 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q0 .x11 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q2 := advance q1 (b + 4#64) .x15 8#64
  have fr2 : ProtectedFrame c.footprint c.p.start q2 :=
    frame_trans fr1 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc2 : q2.regs.get? .PC = some (b + 4#64) := read_put _ _ _
  have step1 : (retireDecoded executeSite 2 (instructionSites[1].2.2)).run q1 = .ok true q2 := by
    have nextPC : b + 2#64 + BitVec.ofNat 64 2 = b + 4#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q1 (instructionSites[1].2.2) (b + 2#64) 2 qpc1 .x15 8#64
      (by decide)
    simpa [q2, nextPC] using step (by rfl)
  have edge1 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q2 events u) :
      Fetched c.p.target q1 (traceAt c 2 :: events) u := by
    refine fetchedAt c fr1 (row := instructionSites[1]) (List.getElem_mem (by decide))
      qpc1 (separate 2 (by decide)) (aligned 2 (by decide)) ?_ step1 tail
    rfl

  let q3 := flow q2 (b + 8#64)
  have fr3 : ProtectedFrame c.footprint c.p.start q3 :=
    frame_trans fr2 (frame_flow _ _ _)
  have qpc3 : q3.regs.get? .PC = some (b + 8#64) := read_put _ _ _
  have step2 : (retireDecoded executeSite 4 (instructionSites[2].2.2)).run q2 = .ok true q3 := by
    let stage := put q2 .nextPC (b + 8#64)
    have staged := frame_staged c fr2 (b + 8#64)
    have atPC : stage.regs.get? .PC = some (b + 4#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc2
    have reglhs : stage.regs.get? .x14 = some n := by
      simp [stage, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 14#5)).run stage = .ok n stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x14 _ reglhs]
    have regrhs : stage.regs.get? .x15 = some (8#64) := by
      simp [stage, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have rhs : (rX_bits (r 15#5)).run stage = .ok (8#64) stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regrhs]
    have dest : (b + 4#64) + sign_extend (m := 64) (128#13) = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 4#64) + sign_extend (m := 64) 128#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have effect := execute_branch stage (instructionSites[2].2.2) (b + 4#64) 128 (r 15) (r 14) .BNE
      rfl (by simp) n (8#64) atPC lhs rhs targetAligned (zca_of_frame staged c.misa)
    have fall : (b + 4#64) + BitVec.ofNat 64 4 = b + 8#64 := by simp [BitVec.add_assoc]
    have run : (executeSite (instructionSites[2].2.2)).run stage = .ok (.Retire_Success ()) stage := by
      simpa [condition, clen] using effect
    have effect' : (executeSite (instructionSites[2].2.2)).run
        (put q2 .nextPC (b + 4#64 + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) (put q2 .nextPC (b + 4#64 + BitVec.ofNat 64 4)) := by
      simpa [stage, fall] using run
    simpa [q3, flow, fall] using retire_fallthrough q2 _ _ 4 qpc2 effect'
  have edge2 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q3 events u) :
      Fetched c.p.target q2 (traceAt c 4 :: events) u := by
    refine fetchedAt c fr2 (row := instructionSites[2]) (List.getElem_mem (by decide))
      qpc2 (separate 4 (by decide)) (aligned 4 (by decide)) ?_ step2 tail
    rfl

  let q4 := advance q3 (b + 12#64) .x14 low
  have fr4 : ProtectedFrame c.footprint c.p.start q4 :=
    frame_trans fr3 (frame_advance _ _ _ .x14 _ (by simp [ScratchRegister]))
  have qpc4 : q4.regs.get? .PC = some (b + 12#64) := read_put _ _ _
  have step3 : (retireDecoded executeSite 4 (instructionSites[3].2.2)).run q3 = .ok true q4 := by
    have nextPC : b + 8#64 + BitVec.ofNat 64 4 = b + 12#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q3 (instructionSites[3].2.2) (b + 8#64) 4 qpc3 .x14 low
      (by decide)
    let stage := put q3 .nextPC (b + 12#64)
    have effect : (executeSite (instructionSites[3].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x14 low) := by
      have regpointer : stage.regs.get? .x10 = some cid := by
        simp [stage, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 10#5)).run stage = .ok cid stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ regpointer]
      have frame := frame_staged c fr3 (b + 12#64)
      have data := read_byte c frame pointer (off := 0) (by simpa [cid, node] using c.cidLoad length8 0 (by decide)) (by exact Nat.mod_one _)
      change (execute_LOAD 0 (r 10) (r 14) true 1).run stage = _
      apply execute_load stage _ 1 0 (r 10) (r 14) true _ (by decide)
      · simpa using data
      · simpa [low, wordByte, mappedBytes, m, extend_value] using
          write_unsigned_byte14 stage (c.mapping.byteAt cid)
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q4, nextPC] using step ready
  have edge3 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q4 events u) :
      Fetched c.p.target q3 (traceAt c 8 :: events) u := by
    refine fetchedAt c fr3 (row := instructionSites[3]) (List.getElem_mem (by decide))
      qpc3 (separate 8 (by decide)) (aligned 8 (by decide)) ?_ step3 tail
    have regseen : q3.regs.get? .x10 = some cid := by
      simp [q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 10#5)).run q3 = .ok cid q3 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q3 .x10 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q5 := advance q4 (b + 16#64) .x15 high
  have fr5 : ProtectedFrame c.footprint c.p.start q5 :=
    frame_trans fr4 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc5 : q5.regs.get? .PC = some (b + 16#64) := read_put _ _ _
  have step4 : (retireDecoded executeSite 4 (instructionSites[4].2.2)).run q4 = .ok true q5 := by
    have nextPC : b + 12#64 + BitVec.ofNat 64 4 = b + 16#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q4 (instructionSites[4].2.2) (b + 12#64) 4 qpc4 .x15 high
      (by decide)
    let stage := put q4 .nextPC (b + 16#64)
    have effect : (executeSite (instructionSites[4].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 high) := by
      have regpointer : stage.regs.get? .x10 = some cid := by
        simp [stage, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 10#5)).run stage = .ok cid stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ regpointer]
      have frame := frame_staged c fr4 (b + 16#64)
      have data := read_byte c frame pointer (off := 1) (by simpa [cid, node] using c.cidLoad length8 1 (by decide)) (by exact Nat.mod_one _)
      change (execute_LOAD 1 (r 10) (r 15) true 1).run stage = _
      apply execute_load stage _ 1 1 (r 10) (r 15) true _ (by decide)
      · simpa using data
      · rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q5, nextPC] using step ready
  have edge4 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q5 events u) :
      Fetched c.p.target q4 (traceAt c 12 :: events) u := by
    refine fetchedAt c fr4 (row := instructionSites[4]) (List.getElem_mem (by decide))
      qpc4 (separate 12 (by decide)) (aligned 12 (by decide)) ?_ step4 tail
    have regseen : q4.regs.get? .x10 = some cid := by
      simp [q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 10#5)).run q4 = .ok cid q4 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q4 .x10 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q6 := advance q5 (b + 18#64) .x15 (high <<< (8 : Nat))
  have fr6 : ProtectedFrame c.footprint c.p.start q6 :=
    frame_trans fr5 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc6 : q6.regs.get? .PC = some (b + 18#64) := read_put _ _ _
  have step5 : (retireDecoded executeSite 2 (instructionSites[5].2.2)).run q5 = .ok true q6 := by
    have nextPC : b + 16#64 + BitVec.ofNat 64 2 = b + 18#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q5 (instructionSites[5].2.2) (b + 16#64) 2 qpc5 .x15 (high <<< (8 : Nat))
      (by decide)
    let stage := put q5 .nextPC (b + 18#64)
    have effect : (executeSite (instructionSites[5].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (high <<< (8 : Nat))) := by
      have regvalue : stage.regs.get? .x15 = some high := by
        simp [stage, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have value : (rX_bits (r 15#5)).run stage = .ok high stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regvalue]
      change (execute_SHIFTIOP 8 (r 15) (r 15) .SLLI).run stage = _
      simp only [execute_SHIFTIOP, run_bind, run_pure]
      erw [value]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q6, nextPC] using step ready
  have edge5 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q6 events u) :
      Fetched c.p.target q5 (traceAt c 16 :: events) u := by
    refine fetchedAt c fr5 (row := instructionSites[5]) (List.getElem_mem (by decide))
      qpc5 (separate 16 (by decide)) (aligned 16 (by decide)) ?_ step5 tail
    rfl

  let q7 := advance q6 (b + 20#64) .x14 idx
  have fr7 : ProtectedFrame c.footprint c.p.start q7 :=
    frame_trans fr6 (frame_advance _ _ _ .x14 _ (by simp [ScratchRegister]))
  have qpc7 : q7.regs.get? .PC = some (b + 20#64) := read_put _ _ _
  have step6 : (retireDecoded executeSite 2 (instructionSites[6].2.2)).run q6 = .ok true q7 := by
    have nextPC : b + 18#64 + BitVec.ofNat 64 2 = b + 20#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q6 (instructionSites[6].2.2) (b + 18#64) 2 qpc6 .x14 idx
      (by decide)
    let stage := put q6 .nextPC (b + 20#64)
    have effect : (executeSite (instructionSites[6].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x14 idx) := by
      have regleft : stage.regs.get? .x14 = some low := by
        simp [stage, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 14#5)).run stage = .ok low stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x14 _ regleft]
      have regright : stage.regs.get? .x15 = some (high <<< (8 : Nat)) := by
        simp [stage, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 15#5)).run stage = .ok (high <<< (8 : Nat)) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regright]
      change (execute_RTYPE (r 15) (r 14) (r 14) .OR).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q7, nextPC] using step ready
  have edge6 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q7 events u) :
      Fetched c.p.target q6 (traceAt c 18 :: events) u := by
    refine fetchedAt c fr6 (row := instructionSites[6]) (List.getElem_mem (by decide))
      qpc6 (separate 18 (by decide)) (aligned 18 (by decide)) ?_ step6 tail
    rfl

  let q8 := advance q7 (b + 24#64) .x15 count
  have fr8 : ProtectedFrame c.footprint c.p.start q8 :=
    frame_trans fr7 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc8 : q8.regs.get? .PC = some (b + 24#64) := read_put _ _ _
  have step7 : (retireDecoded executeSite 4 (instructionSites[7].2.2)).run q7 = .ok true q8 := by
    have nextPC : b + 20#64 + BitVec.ofNat 64 4 = b + 24#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q7 (instructionSites[7].2.2) (b + 20#64) 4 qpc7 .x15 count
      (by decide)
    let stage := put q7 .nextPC (b + 24#64)
    have effect : (executeSite (instructionSites[7].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 count) := by
      have regpointer : stage.regs.get? .x12 = some node := by
        simp [stage, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 12#5)).run stage = .ok node stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x12 _ regpointer]
      have frame := frame_staged c fr7 (b + 24#64)
      have data := read_word c frame pointer (off := 920) (by simpa [cid, node] using countRead) (by exact word_address_align _ _ e.layout.nodeAligned (by decide))
      change (execute_LOAD 920 (r 12) (r 15) false 8).run stage = _
      apply execute_load stage _ 8 920 (r 12) (r 15) false _ (by decide)
      · simpa using data
      · rw [signed_word]
        rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q8, nextPC] using step ready
  have edge7 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q8 events u) :
      Fetched c.p.target q7 (traceAt c 20 :: events) u := by
    refine fetchedAt c fr7 (row := instructionSites[7]) (List.getElem_mem (by decide))
      qpc7 (separate 20 (by decide)) (aligned 20 (by decide)) ?_ step7 tail
    have regseen : q7.regs.get? .x12 = some node := by
      simp [q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 12#5)).run q7 = .ok node q7 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q7 .x12 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q9 := flow q8 (b + 28#64)
  have fr9 : ProtectedFrame c.footprint c.p.start q9 :=
    frame_trans fr8 (frame_flow _ _ _)
  have qpc9 : q9.regs.get? .PC = some (b + 28#64) := read_put _ _ _
  have step8 (inside : idx.toNat < count.toNat) : (retireDecoded executeSite 4 (instructionSites[8].2.2)).run q8 = .ok true q9 := by
    let stage := put q8 .nextPC (b + 28#64)
    have staged := frame_staged c fr8 (b + 28#64)
    have atPC : stage.regs.get? .PC = some (b + 24#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc8
    have reglhs : stage.regs.get? .x14 = some idx := by
      simp [stage, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 14#5)).run stage = .ok idx stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x14 _ reglhs]
    have regrhs : stage.regs.get? .x15 = some count := by
      simp [stage, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have rhs : (rX_bits (r 15#5)).run stage = .ok count stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regrhs]
    have dest : (b + 24#64) + sign_extend (m := 64) (108#13) = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 24#64) + sign_extend (m := 64) 108#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have effect := execute_branch stage (instructionSites[8].2.2) (b + 24#64) 108 (r 15) (r 14) .BGEU
      rfl (by simp) idx count atPC lhs rhs targetAligned (zca_of_frame staged c.misa)
    have fall : (b + 24#64) + BitVec.ofNat 64 4 = b + 28#64 := by simp [BitVec.add_assoc]
    have run : (executeSite (instructionSites[8].2.2)).run stage = .ok (.Retire_Success ()) stage := by
      simpa [condition, Nat.not_le.mpr inside] using effect
    have effect' : (executeSite (instructionSites[8].2.2)).run
        (put q8 .nextPC (b + 24#64 + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) (put q8 .nextPC (b + 24#64 + BitVec.ofNat 64 4)) := by
      simpa [stage, fall] using run
    simpa [q9, flow, fall] using retire_fallthrough q8 _ _ 4 qpc8 effect'
  have edge8 (inside : idx.toNat < count.toNat) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q9 events u) :
      Fetched c.p.target q8 (traceAt c 24 :: events) u := by
    refine fetchedAt c fr8 (row := instructionSites[8]) (List.getElem_mem (by decide))
      qpc8 (separate 24 (by decide)) (aligned 24 (by decide)) ?_ (step8 inside) tail
    rfl

  let q10 := advance q9 (b + 32#64) .x15 table
  have fr10 : ProtectedFrame c.footprint c.p.start q10 :=
    frame_trans fr9 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc10 : q10.regs.get? .PC = some (b + 32#64) := read_put _ _ _
  have step9 : (retireDecoded executeSite 4 (instructionSites[9].2.2)).run q9 = .ok true q10 := by
    have nextPC : b + 28#64 + BitVec.ofNat 64 4 = b + 32#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q9 (instructionSites[9].2.2) (b + 28#64) 4 qpc9 .x15 table
      (by decide)
    let stage := put q9 .nextPC (b + 32#64)
    have effect : (executeSite (instructionSites[9].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 table) := by
      have regpointer : stage.regs.get? .x12 = some node := by
        simp [stage, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 12#5)).run stage = .ok node stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x12 _ regpointer]
      have frame := frame_staged c fr9 (b + 32#64)
      have data := read_word c frame pointer (off := 912) (by simpa [cid, node] using tableRead) (by exact word_address_align _ _ e.layout.nodeAligned (by decide))
      change (execute_LOAD 912 (r 12) (r 15) false 8).run stage = _
      apply execute_load stage _ 8 912 (r 12) (r 15) false _ (by decide)
      · simpa using data
      · rw [signed_word]
        rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q10, nextPC] using step ready
  have edge9 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q10 events u) :
      Fetched c.p.target q9 (traceAt c 28 :: events) u := by
    refine fetchedAt c fr9 (row := instructionSites[9]) (List.getElem_mem (by decide))
      qpc9 (separate 28 (by decide)) (aligned 28 (by decide)) ?_ step9 tail
    have regseen : q9.regs.get? .x12 = some node := by
      simp [q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 12#5)).run q9 = .ok node q9 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q9 .x12 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q11 := advance q10 (b + 36#64) .x16 315#64
  have fr11 : ProtectedFrame c.footprint c.p.start q11 :=
    frame_trans fr10 (frame_advance _ _ _ .x16 _ (by simp [ScratchRegister]))
  have qpc11 : q11.regs.get? .PC = some (b + 36#64) := read_put _ _ _
  have step10 : (retireDecoded executeSite 4 (instructionSites[10].2.2)).run q10 = .ok true q11 := by
    have nextPC : b + 32#64 + BitVec.ofNat 64 4 = b + 36#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q10 (instructionSites[10].2.2) (b + 32#64) 4 qpc10 .x16 315#64
      (by decide)
    simpa [q11, nextPC] using step (by rfl)
  have edge10 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q11 events u) :
      Fetched c.p.target q10 (traceAt c 32 :: events) u := by
    refine fetchedAt c fr10 (row := instructionSites[10]) (List.getElem_mem (by decide))
      qpc10 (separate 32 (by decide)) (aligned 32 (by decide)) ?_ step10 tail
    rfl

  let q12 := advance q11 (b + 40#64) .x16 (idx * 315#64)
  have fr12 : ProtectedFrame c.footprint c.p.start q12 :=
    frame_trans fr11 (frame_advance _ _ _ .x16 _ (by simp [ScratchRegister]))
  have qpc12 : q12.regs.get? .PC = some (b + 40#64) := read_put _ _ _
  have step11 : (retireDecoded executeSite 4 (instructionSites[11].2.2)).run q11 = .ok true q12 := by
    have nextPC : b + 36#64 + BitVec.ofNat 64 4 = b + 40#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q11 (instructionSites[11].2.2) (b + 36#64) 4 qpc11 .x16 (idx * 315#64)
      (by decide)
    let stage := put q11 .nextPC (b + 40#64)
    have effect : (executeSite (instructionSites[11].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x16 (idx * 315#64)) := by
      have regleft : stage.regs.get? .x14 = some idx := by
        simp [stage, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 14#5)).run stage = .ok idx stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x14 _ regleft]
      have regright : stage.regs.get? .x16 = some (315#64) := by
        simp [stage, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 16#5)).run stage = .ok (315#64) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x16 _ regright]
      change (execute_MUL (r 16) (r 14) (r 16) mulLow).run stage = _
      simp only [execute_MUL, run_bind, mulLow, run_pure]
      erw [left]
      dsimp only
      erw [right]
      dsimp only
      erw [lowMul]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q12, nextPC] using step ready
  have edge11 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q12 events u) :
      Fetched c.p.target q11 (traceAt c 36 :: events) u := by
    refine fetchedAt c fr11 (row := instructionSites[11]) (List.getElem_mem (by decide))
      qpc11 (separate 36 (by decide)) (aligned 36 (by decide)) ?_ step11 tail
    rfl

  let q13 := advance q12 (b + 42#64) .x16 (idx * 315#64 <<< (3 : Nat))
  have fr13 : ProtectedFrame c.footprint c.p.start q13 :=
    frame_trans fr12 (frame_advance _ _ _ .x16 _ (by simp [ScratchRegister]))
  have qpc13 : q13.regs.get? .PC = some (b + 42#64) := read_put _ _ _
  have step12 : (retireDecoded executeSite 2 (instructionSites[12].2.2)).run q12 = .ok true q13 := by
    have nextPC : b + 40#64 + BitVec.ofNat 64 2 = b + 42#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q12 (instructionSites[12].2.2) (b + 40#64) 2 qpc12 .x16 (idx * 315#64 <<< (3 : Nat))
      (by decide)
    let stage := put q12 .nextPC (b + 42#64)
    have effect : (executeSite (instructionSites[12].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x16 (idx * 315#64 <<< (3 : Nat))) := by
      have regvalue : stage.regs.get? .x16 = some (idx * 315#64) := by
        simp [stage, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have value : (rX_bits (r 16#5)).run stage = .ok (idx * 315#64) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x16 _ regvalue]
      change (execute_SHIFTIOP 3 (r 16) (r 16) .SLLI).run stage = _
      simpa only [BitVec.shiftLeft_eq_mul_twoPow, BitVec.mul_assoc] using
        execute_shift_three stage (idx * 315#64) value
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q13, nextPC] using step ready
  have edge12 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q13 events u) :
      Fetched c.p.target q12 (traceAt c 40 :: events) u := by
    refine fetchedAt c fr12 (row := instructionSites[12]) (List.getElem_mem (by decide))
      qpc12 (separate 40 (by decide)) (aligned 40 (by decide)) ?_ step12 tail
    rfl

  let q14 := advance q13 (b + 44#64) .x16 off
  have fr14 : ProtectedFrame c.footprint c.p.start q14 :=
    frame_trans fr13 (frame_advance _ _ _ .x16 _ (by simp [ScratchRegister]))
  have qpc14 : q14.regs.get? .PC = some (b + 44#64) := read_put _ _ _
  have step13 : (retireDecoded executeSite 2 (instructionSites[13].2.2)).run q13 = .ok true q14 := by
    have nextPC : b + 42#64 + BitVec.ofNat 64 2 = b + 44#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q13 (instructionSites[13].2.2) (b + 42#64) 2 qpc13 .x16 off
      (by decide)
    let stage := put q13 .nextPC (b + 44#64)
    have effect : (executeSite (instructionSites[13].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x16 off) := by
      have regleft : stage.regs.get? .x16 = some (idx * 315#64 <<< (3 : Nat)) := by
        simp [stage, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 16#5)).run stage = .ok (idx * 315#64 <<< (3 : Nat)) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x16 _ regleft]
      have regright : stage.regs.get? .x15 = some table := by
        simp [stage, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 15#5)).run stage = .ok table stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regright]
      change (execute_RTYPE (r 15) (r 16) (r 16) .ADD).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q14, nextPC] using step ready
  have edge13 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q14 events u) :
      Fetched c.p.target q13 (traceAt c 42 :: events) u := by
    refine fetchedAt c fr13 (row := instructionSites[13]) (List.getElem_mem (by decide))
      qpc13 (separate 42 (by decide)) (aligned 42 (by decide)) ?_ step13 tail
    rfl

  let q15 := advance q14 (b + 48#64) .x17 slot
  have fr15 : ProtectedFrame c.footprint c.p.start q15 :=
    frame_trans fr14 (frame_advance _ _ _ .x17 _ (by simp [ScratchRegister]))
  have qpc15 : q15.regs.get? .PC = some (b + 48#64) := read_put _ _ _
  have step14 : (retireDecoded executeSite 4 (instructionSites[14].2.2)).run q14 = .ok true q15 := by
    have nextPC : b + 44#64 + BitVec.ofNat 64 4 = b + 48#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q14 (instructionSites[14].2.2) (b + 44#64) 4 qpc14 .x17 slot
      (by decide)
    let stage := put q14 .nextPC (b + 48#64)
    have effect : (executeSite (instructionSites[14].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x17 slot) := by
      have regleft : stage.regs.get? .x12 = some node := by
        simp [stage, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 12#5)).run stage = .ok node stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x12 _ regleft]
      have regright : stage.regs.get? .x16 = some off := by
        simp [stage, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 16#5)).run stage = .ok off stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x16 _ regright]
      change (execute_RTYPE (r 16) (r 12) (r 17) .ADD).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q15, nextPC] using step ready
  have edge14 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q15 events u) :
      Fetched c.p.target q14 (traceAt c 44 :: events) u := by
    refine fetchedAt c fr14 (row := instructionSites[14]) (List.getElem_mem (by decide))
      qpc14 (separate 44 (by decide)) (aligned 44 (by decide)) ?_ step14 tail
    rfl

  let q16 := advance q15 (b + 52#64) .x15 (used.setWidth 64)
  have fr16 : ProtectedFrame c.footprint c.p.start q16 :=
    frame_trans fr15 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc16 : q16.regs.get? .PC = some (b + 52#64) := read_put _ _ _
  have step15 (inside : idx.toNat < count.toNat) : (retireDecoded executeSite 4 (instructionSites[15].2.2)).run q15 = .ok true q16 := by
    have nextPC : b + 48#64 + BitVec.ofNat 64 4 = b + 52#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q15 (instructionSites[15].2.2) (b + 48#64) 4 qpc15 .x15 (used.setWidth 64)
      (by decide)
    let stage := put q15 .nextPC (b + 52#64)
    have effect : (executeSite (instructionSites[15].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (used.setWidth 64)) := by
      have regpointer : stage.regs.get? .x17 = some slot := by
        simp [stage, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 17#5)).run stage = .ok slot stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x17 _ regpointer]
      have frame := frame_staged c fr15 (b + 52#64)
      have data := read_dword c frame pointer (off := 4) (by simpa [cid, node] using slotRead inside 4 4 (Or.inl rfl) (by decide) (by decide)) (by have w := word_address_align slot 0 slotAligned (by decide); simp at w; simp [BitVec.toNat_add]; omega)
      change (execute_LOAD 4 (r 17) (r 15) true 4).run stage = _
      apply execute_load stage _ 4 4 (r 17) (r 15) true _ (by decide)
      · simpa using data
      · rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q16, nextPC] using step ready
  have edge15 (inside : idx.toNat < count.toNat) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q16 events u) :
      Fetched c.p.target q15 (traceAt c 48 :: events) u := by
    refine fetchedAt c fr15 (row := instructionSites[15]) (List.getElem_mem (by decide))
      qpc15 (separate 48 (by decide)) (aligned 48 (by decide)) ?_ (step15 inside) tail
    have regseen : q15.regs.get? .x17 = some slot := by
      simp [q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 17#5)).run q15 = .ok slot q15 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q15 .x17 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q17 := flow q16 (b + 54#64)
  have fr17 : ProtectedFrame c.footprint c.p.start q17 :=
    frame_trans fr16 (frame_flow _ _ _)
  have qpc17 : q17.regs.get? .PC = some (b + 54#64) := read_put _ _ _
  have step16 (unused : used ≠ 0#32) : (retireDecoded executeSite 2 (instructionSites[16].2.2)).run q16 = .ok true q17 := by
    let stage := put q16 .nextPC (b + 54#64)
    have staged := frame_staged c fr16 (b + 54#64)
    have atPC : stage.regs.get? .PC = some (b + 52#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc16
    have reglhs : stage.regs.get? .x15 = some (used.setWidth 64) := by
      simp [stage, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 15#5)).run stage = .ok (used.setWidth 64) stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ reglhs]
    have rhs : (rX_bits (r 0#5)).run stage = .ok (0#64) stage := rfl
    have dest : (b + 52#64) + sign_extend (m := 64) (80#13) = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 52#64) + sign_extend (m := 64) 80#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have effect := execute_branch stage (instructionSites[16].2.2) (b + 52#64) 80 (r 0) (r 15) .BEQ
      rfl (by simp) (used.setWidth 64) (0#64) atPC lhs rhs targetAligned (zca_of_frame staged c.misa)
    have fall : (b + 52#64) + BitVec.ofNat 64 2 = b + 54#64 := by simp [BitVec.add_assoc]
    have useWord : used.setWidth 64 ≠ 0#64 := by
      intro z
      apply unused
      simpa using congrArg (BitVec.setWidth 32) z
    have run : (executeSite (instructionSites[16].2.2)).run stage = .ok (.Retire_Success ()) stage := by
      simpa [condition, unused, useWord] using effect
    have effect' : (executeSite (instructionSites[16].2.2)).run
        (put q16 .nextPC (b + 52#64 + BitVec.ofNat 64 2)) =
        .ok (.Retire_Success ()) (put q16 .nextPC (b + 52#64 + BitVec.ofNat 64 2)) := by
      simpa [stage, fall] using run
    simpa [q17, flow, fall] using retire_fallthrough q16 _ _ 2 qpc16 effect'
  have edge16 (unused : used ≠ 0#32) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q17 events u) :
      Fetched c.p.target q16 (traceAt c 52 :: events) u := by
    refine fetchedAt c fr16 (row := instructionSites[16]) (List.getElem_mem (by decide))
      qpc16 (separate 52 (by decide)) (aligned 52 (by decide)) ?_ (step16 unused) tail
    rfl

  let q18 := advance q17 (b + 58#64) .x15 (upperWire m cid 0)
  have fr18 : ProtectedFrame c.footprint c.p.start q18 :=
    frame_trans fr17 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc18 : q18.regs.get? .PC = some (b + 58#64) := read_put _ _ _
  have step17 : (retireDecoded executeSite 4 (instructionSites[17].2.2)).run q17 = .ok true q18 := by
    have nextPC : b + 54#64 + BitVec.ofNat 64 4 = b + 58#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q17 (instructionSites[17].2.2) (b + 54#64) 4 qpc17 .x15 (upperWire m cid 0)
      (by decide)
    let stage := put q17 .nextPC (b + 58#64)
    have effect : (executeSite (instructionSites[17].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 0)) := by
      have regpointer : stage.regs.get? .x10 = some cid := by
        simp [stage, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 10#5)).run stage = .ok cid stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ regpointer]
      have frame := frame_staged c fr17 (b + 58#64)
      have data := read_byte c frame pointer (off := 7) (by simpa [cid, node] using c.cidLoad length8 7 (by decide)) (by exact Nat.mod_one _)
      change (execute_LOAD 7 (r 10) (r 15) true 1).run stage = _
      apply execute_load stage _ 1 7 (r 10) (r 15) true _ (by decide)
      · simpa using data
      · rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q18, nextPC] using step ready
  have edge17 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q18 events u) :
      Fetched c.p.target q17 (traceAt c 54 :: events) u := by
    refine fetchedAt c fr17 (row := instructionSites[17]) (List.getElem_mem (by decide))
      qpc17 (separate 54 (by decide)) (aligned 54 (by decide)) ?_ step17 tail
    have regseen : q17.regs.get? .x10 = some cid := by
      simp [q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 10#5)).run q17 = .ok cid q17 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q17 .x10 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q19 := advance q18 (b + 62#64) .x5 (wordByte m cid 6)
  have fr19 : ProtectedFrame c.footprint c.p.start q19 :=
    frame_trans fr18 (frame_advance _ _ _ .x5 _ (by simp [ScratchRegister]))
  have qpc19 : q19.regs.get? .PC = some (b + 62#64) := read_put _ _ _
  have step18 : (retireDecoded executeSite 4 (instructionSites[18].2.2)).run q18 = .ok true q19 := by
    have nextPC : b + 58#64 + BitVec.ofNat 64 4 = b + 62#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q18 (instructionSites[18].2.2) (b + 58#64) 4 qpc18 .x5 (wordByte m cid 6)
      (by decide)
    let stage := put q18 .nextPC (b + 62#64)
    have effect : (executeSite (instructionSites[18].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x5 (wordByte m cid 6)) := by
      have regpointer : stage.regs.get? .x10 = some cid := by
        simp [stage, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 10#5)).run stage = .ok cid stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ regpointer]
      have frame := frame_staged c fr18 (b + 62#64)
      have data := read_byte c frame pointer (off := 6) (by simpa [cid, node] using c.cidLoad length8 6 (by decide)) (by exact Nat.mod_one _)
      change (execute_LOAD 6 (r 10) (r 5) true 1).run stage = _
      apply execute_load stage _ 1 6 (r 10) (r 5) true _ (by decide)
      · simpa using data
      · rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q19, nextPC] using step ready
  have edge18 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q19 events u) :
      Fetched c.p.target q18 (traceAt c 58 :: events) u := by
    refine fetchedAt c fr18 (row := instructionSites[18]) (List.getElem_mem (by decide))
      qpc18 (separate 58 (by decide)) (aligned 58 (by decide)) ?_ step18 tail
    have regseen : q18.regs.get? .x10 = some cid := by
      simp [q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 10#5)).run q18 = .ok cid q18 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q18 .x10 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q20 := advance q19 (b + 64#64) .x15 (upperWire m cid 0 <<< (8 : Nat))
  have fr20 : ProtectedFrame c.footprint c.p.start q20 :=
    frame_trans fr19 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc20 : q20.regs.get? .PC = some (b + 64#64) := read_put _ _ _
  have step19 : (retireDecoded executeSite 2 (instructionSites[19].2.2)).run q19 = .ok true q20 := by
    have nextPC : b + 62#64 + BitVec.ofNat 64 2 = b + 64#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q19 (instructionSites[19].2.2) (b + 62#64) 2 qpc19 .x15 (upperWire m cid 0 <<< (8 : Nat))
      (by decide)
    let stage := put q19 .nextPC (b + 64#64)
    have effect : (executeSite (instructionSites[19].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 0 <<< (8 : Nat))) := by
      have regvalue : stage.regs.get? .x15 = some (upperWire m cid 0) := by
        simp [stage, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have value : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 0) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regvalue]
      change (execute_SHIFTIOP 8 (r 15) (r 15) .SLLI).run stage = _
      simp only [execute_SHIFTIOP, run_bind, run_pure]
      erw [value]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q20, nextPC] using step ready
  have edge19 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q20 events u) :
      Fetched c.p.target q19 (traceAt c 62 :: events) u := by
    refine fetchedAt c fr19 (row := instructionSites[19]) (List.getElem_mem (by decide))
      qpc19 (separate 62 (by decide)) (aligned 62 (by decide)) ?_ step19 tail
    rfl

  let q21 := advance q20 (b + 68#64) .x15 (upperWire m cid 1)
  have fr21 : ProtectedFrame c.footprint c.p.start q21 :=
    frame_trans fr20 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc21 : q21.regs.get? .PC = some (b + 68#64) := read_put _ _ _
  have step20 : (retireDecoded executeSite 4 (instructionSites[20].2.2)).run q20 = .ok true q21 := by
    have nextPC : b + 64#64 + BitVec.ofNat 64 4 = b + 68#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q20 (instructionSites[20].2.2) (b + 64#64) 4 qpc20 .x15 (upperWire m cid 1)
      (by decide)
    let stage := put q20 .nextPC (b + 68#64)
    have effect : (executeSite (instructionSites[20].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 1)) := by
      have regleft : stage.regs.get? .x15 = some (upperWire m cid 0 <<< (8 : Nat)) := by
        simp [stage, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 0 <<< (8 : Nat)) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regleft]
      have regright : stage.regs.get? .x5 = some (wordByte m cid 6) := by
        simp [stage, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 5#5)).run stage = .ok (wordByte m cid 6) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ regright]
      change (execute_RTYPE (r 5) (r 15) (r 15) .OR).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q21, nextPC] using step ready
  have edge20 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q21 events u) :
      Fetched c.p.target q20 (traceAt c 64 :: events) u := by
    refine fetchedAt c fr20 (row := instructionSites[20]) (List.getElem_mem (by decide))
      qpc20 (separate 64 (by decide)) (aligned 64 (by decide)) ?_ step20 tail
    rfl

  let q22 := advance q21 (b + 72#64) .x5 (wordByte m cid 5)
  have fr22 : ProtectedFrame c.footprint c.p.start q22 :=
    frame_trans fr21 (frame_advance _ _ _ .x5 _ (by simp [ScratchRegister]))
  have qpc22 : q22.regs.get? .PC = some (b + 72#64) := read_put _ _ _
  have step21 : (retireDecoded executeSite 4 (instructionSites[21].2.2)).run q21 = .ok true q22 := by
    have nextPC : b + 68#64 + BitVec.ofNat 64 4 = b + 72#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q21 (instructionSites[21].2.2) (b + 68#64) 4 qpc21 .x5 (wordByte m cid 5)
      (by decide)
    let stage := put q21 .nextPC (b + 72#64)
    have effect : (executeSite (instructionSites[21].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x5 (wordByte m cid 5)) := by
      have regpointer : stage.regs.get? .x10 = some cid := by
        simp [stage, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 10#5)).run stage = .ok cid stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ regpointer]
      have frame := frame_staged c fr21 (b + 72#64)
      have data := read_byte c frame pointer (off := 5) (by simpa [cid, node] using c.cidLoad length8 5 (by decide)) (by exact Nat.mod_one _)
      change (execute_LOAD 5 (r 10) (r 5) true 1).run stage = _
      apply execute_load stage _ 1 5 (r 10) (r 5) true _ (by decide)
      · simpa using data
      · rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q22, nextPC] using step ready
  have edge21 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q22 events u) :
      Fetched c.p.target q21 (traceAt c 68 :: events) u := by
    refine fetchedAt c fr21 (row := instructionSites[21]) (List.getElem_mem (by decide))
      qpc21 (separate 68 (by decide)) (aligned 68 (by decide)) ?_ step21 tail
    have regseen : q21.regs.get? .x10 = some cid := by
      simp [q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 10#5)).run q21 = .ok cid q21 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q21 .x10 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q23 := advance q22 (b + 74#64) .x15 (upperWire m cid 1 <<< (8 : Nat))
  have fr23 : ProtectedFrame c.footprint c.p.start q23 :=
    frame_trans fr22 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc23 : q23.regs.get? .PC = some (b + 74#64) := read_put _ _ _
  have step22 : (retireDecoded executeSite 2 (instructionSites[22].2.2)).run q22 = .ok true q23 := by
    have nextPC : b + 72#64 + BitVec.ofNat 64 2 = b + 74#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q22 (instructionSites[22].2.2) (b + 72#64) 2 qpc22 .x15 (upperWire m cid 1 <<< (8 : Nat))
      (by decide)
    let stage := put q22 .nextPC (b + 74#64)
    have effect : (executeSite (instructionSites[22].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 1 <<< (8 : Nat))) := by
      have regvalue : stage.regs.get? .x15 = some (upperWire m cid 1) := by
        simp [stage, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have value : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 1) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regvalue]
      change (execute_SHIFTIOP 8 (r 15) (r 15) .SLLI).run stage = _
      simp only [execute_SHIFTIOP, run_bind, run_pure]
      erw [value]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q23, nextPC] using step ready
  have edge22 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q23 events u) :
      Fetched c.p.target q22 (traceAt c 72 :: events) u := by
    refine fetchedAt c fr22 (row := instructionSites[22]) (List.getElem_mem (by decide))
      qpc22 (separate 72 (by decide)) (aligned 72 (by decide)) ?_ step22 tail
    rfl

  let q24 := advance q23 (b + 78#64) .x15 (upperWire m cid 2)
  have fr24 : ProtectedFrame c.footprint c.p.start q24 :=
    frame_trans fr23 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc24 : q24.regs.get? .PC = some (b + 78#64) := read_put _ _ _
  have step23 : (retireDecoded executeSite 4 (instructionSites[23].2.2)).run q23 = .ok true q24 := by
    have nextPC : b + 74#64 + BitVec.ofNat 64 4 = b + 78#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q23 (instructionSites[23].2.2) (b + 74#64) 4 qpc23 .x15 (upperWire m cid 2)
      (by decide)
    let stage := put q23 .nextPC (b + 78#64)
    have effect : (executeSite (instructionSites[23].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 2)) := by
      have regleft : stage.regs.get? .x15 = some (upperWire m cid 1 <<< (8 : Nat)) := by
        simp [stage, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 1 <<< (8 : Nat)) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regleft]
      have regright : stage.regs.get? .x5 = some (wordByte m cid 5) := by
        simp [stage, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 5#5)).run stage = .ok (wordByte m cid 5) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ regright]
      change (execute_RTYPE (r 5) (r 15) (r 15) .OR).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q24, nextPC] using step ready
  have edge23 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q24 events u) :
      Fetched c.p.target q23 (traceAt c 74 :: events) u := by
    refine fetchedAt c fr23 (row := instructionSites[23]) (List.getElem_mem (by decide))
      qpc23 (separate 74 (by decide)) (aligned 74 (by decide)) ?_ step23 tail
    rfl

  let q25 := advance q24 (b + 82#64) .x5 (wordByte m cid 4)
  have fr25 : ProtectedFrame c.footprint c.p.start q25 :=
    frame_trans fr24 (frame_advance _ _ _ .x5 _ (by simp [ScratchRegister]))
  have qpc25 : q25.regs.get? .PC = some (b + 82#64) := read_put _ _ _
  have step24 : (retireDecoded executeSite 4 (instructionSites[24].2.2)).run q24 = .ok true q25 := by
    have nextPC : b + 78#64 + BitVec.ofNat 64 4 = b + 82#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q24 (instructionSites[24].2.2) (b + 78#64) 4 qpc24 .x5 (wordByte m cid 4)
      (by decide)
    let stage := put q24 .nextPC (b + 82#64)
    have effect : (executeSite (instructionSites[24].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x5 (wordByte m cid 4)) := by
      have regpointer : stage.regs.get? .x10 = some cid := by
        simp [stage, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 10#5)).run stage = .ok cid stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ regpointer]
      have frame := frame_staged c fr24 (b + 82#64)
      have data := read_byte c frame pointer (off := 4) (by simpa [cid, node] using c.cidLoad length8 4 (by decide)) (by exact Nat.mod_one _)
      change (execute_LOAD 4 (r 10) (r 5) true 1).run stage = _
      apply execute_load stage _ 1 4 (r 10) (r 5) true _ (by decide)
      · simpa using data
      · rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q25, nextPC] using step ready
  have edge24 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q25 events u) :
      Fetched c.p.target q24 (traceAt c 78 :: events) u := by
    refine fetchedAt c fr24 (row := instructionSites[24]) (List.getElem_mem (by decide))
      qpc24 (separate 78 (by decide)) (aligned 78 (by decide)) ?_ step24 tail
    have regseen : q24.regs.get? .x10 = some cid := by
      simp [q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 10#5)).run q24 = .ok cid q24 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q24 .x10 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q26 := advance q25 (b + 84#64) .x15 (upperWire m cid 2 <<< (8 : Nat))
  have fr26 : ProtectedFrame c.footprint c.p.start q26 :=
    frame_trans fr25 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc26 : q26.regs.get? .PC = some (b + 84#64) := read_put _ _ _
  have step25 : (retireDecoded executeSite 2 (instructionSites[25].2.2)).run q25 = .ok true q26 := by
    have nextPC : b + 82#64 + BitVec.ofNat 64 2 = b + 84#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q25 (instructionSites[25].2.2) (b + 82#64) 2 qpc25 .x15 (upperWire m cid 2 <<< (8 : Nat))
      (by decide)
    let stage := put q25 .nextPC (b + 84#64)
    have effect : (executeSite (instructionSites[25].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 2 <<< (8 : Nat))) := by
      have regvalue : stage.regs.get? .x15 = some (upperWire m cid 2) := by
        simp [stage, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have value : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 2) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regvalue]
      change (execute_SHIFTIOP 8 (r 15) (r 15) .SLLI).run stage = _
      simp only [execute_SHIFTIOP, run_bind, run_pure]
      erw [value]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q26, nextPC] using step ready
  have edge25 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q26 events u) :
      Fetched c.p.target q25 (traceAt c 82 :: events) u := by
    refine fetchedAt c fr25 (row := instructionSites[25]) (List.getElem_mem (by decide))
      qpc25 (separate 82 (by decide)) (aligned 82 (by decide)) ?_ step25 tail
    rfl

  let q27 := advance q26 (b + 88#64) .x15 (upperWire m cid 3)
  have fr27 : ProtectedFrame c.footprint c.p.start q27 :=
    frame_trans fr26 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc27 : q27.regs.get? .PC = some (b + 88#64) := read_put _ _ _
  have step26 : (retireDecoded executeSite 4 (instructionSites[26].2.2)).run q26 = .ok true q27 := by
    have nextPC : b + 84#64 + BitVec.ofNat 64 4 = b + 88#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q26 (instructionSites[26].2.2) (b + 84#64) 4 qpc26 .x15 (upperWire m cid 3)
      (by decide)
    let stage := put q26 .nextPC (b + 88#64)
    have effect : (executeSite (instructionSites[26].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 3)) := by
      have regleft : stage.regs.get? .x15 = some (upperWire m cid 2 <<< (8 : Nat)) := by
        simp [stage, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 2 <<< (8 : Nat)) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regleft]
      have regright : stage.regs.get? .x5 = some (wordByte m cid 4) := by
        simp [stage, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 5#5)).run stage = .ok (wordByte m cid 4) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ regright]
      change (execute_RTYPE (r 5) (r 15) (r 15) .OR).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q27, nextPC] using step ready
  have edge26 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q27 events u) :
      Fetched c.p.target q26 (traceAt c 84 :: events) u := by
    refine fetchedAt c fr26 (row := instructionSites[26]) (List.getElem_mem (by decide))
      qpc26 (separate 84 (by decide)) (aligned 84 (by decide)) ?_ step26 tail
    rfl

  let q28 := advance q27 (b + 92#64) .x5 (wordByte m cid 3)
  have fr28 : ProtectedFrame c.footprint c.p.start q28 :=
    frame_trans fr27 (frame_advance _ _ _ .x5 _ (by simp [ScratchRegister]))
  have qpc28 : q28.regs.get? .PC = some (b + 92#64) := read_put _ _ _
  have step27 : (retireDecoded executeSite 4 (instructionSites[27].2.2)).run q27 = .ok true q28 := by
    have nextPC : b + 88#64 + BitVec.ofNat 64 4 = b + 92#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q27 (instructionSites[27].2.2) (b + 88#64) 4 qpc27 .x5 (wordByte m cid 3)
      (by decide)
    let stage := put q27 .nextPC (b + 92#64)
    have effect : (executeSite (instructionSites[27].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x5 (wordByte m cid 3)) := by
      have regpointer : stage.regs.get? .x10 = some cid := by
        simp [stage, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 10#5)).run stage = .ok cid stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ regpointer]
      have frame := frame_staged c fr27 (b + 92#64)
      have data := read_byte c frame pointer (off := 3) (by simpa [cid, node] using c.cidLoad length8 3 (by decide)) (by exact Nat.mod_one _)
      change (execute_LOAD 3 (r 10) (r 5) true 1).run stage = _
      apply execute_load stage _ 1 3 (r 10) (r 5) true _ (by decide)
      · simpa using data
      · rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q28, nextPC] using step ready
  have edge27 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q28 events u) :
      Fetched c.p.target q27 (traceAt c 88 :: events) u := by
    refine fetchedAt c fr27 (row := instructionSites[27]) (List.getElem_mem (by decide))
      qpc27 (separate 88 (by decide)) (aligned 88 (by decide)) ?_ step27 tail
    have regseen : q27.regs.get? .x10 = some cid := by
      simp [q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 10#5)).run q27 = .ok cid q27 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q27 .x10 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q29 := advance q28 (b + 94#64) .x15 (upperWire m cid 3 <<< (8 : Nat))
  have fr29 : ProtectedFrame c.footprint c.p.start q29 :=
    frame_trans fr28 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc29 : q29.regs.get? .PC = some (b + 94#64) := read_put _ _ _
  have step28 : (retireDecoded executeSite 2 (instructionSites[28].2.2)).run q28 = .ok true q29 := by
    have nextPC : b + 92#64 + BitVec.ofNat 64 2 = b + 94#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q28 (instructionSites[28].2.2) (b + 92#64) 2 qpc28 .x15 (upperWire m cid 3 <<< (8 : Nat))
      (by decide)
    let stage := put q28 .nextPC (b + 94#64)
    have effect : (executeSite (instructionSites[28].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 3 <<< (8 : Nat))) := by
      have regvalue : stage.regs.get? .x15 = some (upperWire m cid 3) := by
        simp [stage, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have value : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 3) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regvalue]
      change (execute_SHIFTIOP 8 (r 15) (r 15) .SLLI).run stage = _
      simp only [execute_SHIFTIOP, run_bind, run_pure]
      erw [value]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q29, nextPC] using step ready
  have edge28 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q29 events u) :
      Fetched c.p.target q28 (traceAt c 92 :: events) u := by
    refine fetchedAt c fr28 (row := instructionSites[28]) (List.getElem_mem (by decide))
      qpc28 (separate 92 (by decide)) (aligned 92 (by decide)) ?_ step28 tail
    rfl

  let q30 := advance q29 (b + 98#64) .x15 (upperWire m cid 4)
  have fr30 : ProtectedFrame c.footprint c.p.start q30 :=
    frame_trans fr29 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc30 : q30.regs.get? .PC = some (b + 98#64) := read_put _ _ _
  have step29 : (retireDecoded executeSite 4 (instructionSites[29].2.2)).run q29 = .ok true q30 := by
    have nextPC : b + 94#64 + BitVec.ofNat 64 4 = b + 98#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q29 (instructionSites[29].2.2) (b + 94#64) 4 qpc29 .x15 (upperWire m cid 4)
      (by decide)
    let stage := put q29 .nextPC (b + 98#64)
    have effect : (executeSite (instructionSites[29].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 4)) := by
      have regleft : stage.regs.get? .x15 = some (upperWire m cid 3 <<< (8 : Nat)) := by
        simp [stage, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 3 <<< (8 : Nat)) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regleft]
      have regright : stage.regs.get? .x5 = some (wordByte m cid 3) := by
        simp [stage, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 5#5)).run stage = .ok (wordByte m cid 3) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ regright]
      change (execute_RTYPE (r 5) (r 15) (r 15) .OR).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q30, nextPC] using step ready
  have edge29 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q30 events u) :
      Fetched c.p.target q29 (traceAt c 94 :: events) u := by
    refine fetchedAt c fr29 (row := instructionSites[29]) (List.getElem_mem (by decide))
      qpc29 (separate 94 (by decide)) (aligned 94 (by decide)) ?_ step29 tail
    rfl

  let q31 := advance q30 (b + 102#64) .x5 (wordByte m cid 2)
  have fr31 : ProtectedFrame c.footprint c.p.start q31 :=
    frame_trans fr30 (frame_advance _ _ _ .x5 _ (by simp [ScratchRegister]))
  have qpc31 : q31.regs.get? .PC = some (b + 102#64) := read_put _ _ _
  have step30 : (retireDecoded executeSite 4 (instructionSites[30].2.2)).run q30 = .ok true q31 := by
    have nextPC : b + 98#64 + BitVec.ofNat 64 4 = b + 102#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q30 (instructionSites[30].2.2) (b + 98#64) 4 qpc30 .x5 (wordByte m cid 2)
      (by decide)
    let stage := put q30 .nextPC (b + 102#64)
    have effect : (executeSite (instructionSites[30].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x5 (wordByte m cid 2)) := by
      have regpointer : stage.regs.get? .x10 = some cid := by
        simp [stage, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 10#5)).run stage = .ok cid stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x10 _ regpointer]
      have frame := frame_staged c fr30 (b + 102#64)
      have data := read_byte c frame pointer (off := 2) (by simpa [cid, node] using c.cidLoad length8 2 (by decide)) (by exact Nat.mod_one _)
      change (execute_LOAD 2 (r 10) (r 5) true 1).run stage = _
      apply execute_load stage _ 1 2 (r 10) (r 5) true _ (by decide)
      · simpa using data
      · rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q31, nextPC] using step ready
  have edge30 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q31 events u) :
      Fetched c.p.target q30 (traceAt c 98 :: events) u := by
    refine fetchedAt c fr30 (row := instructionSites[30]) (List.getElem_mem (by decide))
      qpc30 (separate 98 (by decide)) (aligned 98 (by decide)) ?_ step30 tail
    have regseen : q30.regs.get? .x10 = some cid := by
      simp [q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 10#5)).run q30 = .ok cid q30 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q30 .x10 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q32 := advance q31 (b + 104#64) .x15 (upperWire m cid 4 <<< (8 : Nat))
  have fr32 : ProtectedFrame c.footprint c.p.start q32 :=
    frame_trans fr31 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc32 : q32.regs.get? .PC = some (b + 104#64) := read_put _ _ _
  have step31 : (retireDecoded executeSite 2 (instructionSites[31].2.2)).run q31 = .ok true q32 := by
    have nextPC : b + 102#64 + BitVec.ofNat 64 2 = b + 104#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q31 (instructionSites[31].2.2) (b + 102#64) 2 qpc31 .x15 (upperWire m cid 4 <<< (8 : Nat))
      (by decide)
    let stage := put q31 .nextPC (b + 104#64)
    have effect : (executeSite (instructionSites[31].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 4 <<< (8 : Nat))) := by
      have regvalue : stage.regs.get? .x15 = some (upperWire m cid 4) := by
        simp [stage, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have value : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 4) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regvalue]
      change (execute_SHIFTIOP 8 (r 15) (r 15) .SLLI).run stage = _
      simp only [execute_SHIFTIOP, run_bind, run_pure]
      erw [value]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q32, nextPC] using step ready
  have edge31 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q32 events u) :
      Fetched c.p.target q31 (traceAt c 102 :: events) u := by
    refine fetchedAt c fr31 (row := instructionSites[31]) (List.getElem_mem (by decide))
      qpc31 (separate 102 (by decide)) (aligned 102 (by decide)) ?_ step31 tail
    rfl

  let q33 := advance q32 (b + 108#64) .x15 (upperWire m cid 5)
  have fr33 : ProtectedFrame c.footprint c.p.start q33 :=
    frame_trans fr32 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc33 : q33.regs.get? .PC = some (b + 108#64) := read_put _ _ _
  have step32 : (retireDecoded executeSite 4 (instructionSites[32].2.2)).run q32 = .ok true q33 := by
    have nextPC : b + 104#64 + BitVec.ofNat 64 4 = b + 108#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q32 (instructionSites[32].2.2) (b + 104#64) 4 qpc32 .x15 (upperWire m cid 5)
      (by decide)
    let stage := put q32 .nextPC (b + 108#64)
    have effect : (executeSite (instructionSites[32].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 5)) := by
      have regleft : stage.regs.get? .x15 = some (upperWire m cid 4 <<< (8 : Nat)) := by
        simp [stage, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 4 <<< (8 : Nat)) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regleft]
      have regright : stage.regs.get? .x5 = some (wordByte m cid 2) := by
        simp [stage, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 5#5)).run stage = .ok (wordByte m cid 2) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ regright]
      change (execute_RTYPE (r 5) (r 15) (r 15) .OR).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q33, nextPC] using step ready
  have edge32 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q33 events u) :
      Fetched c.p.target q32 (traceAt c 104 :: events) u := by
    refine fetchedAt c fr32 (row := instructionSites[32]) (List.getElem_mem (by decide))
      qpc32 (separate 104 (by decide)) (aligned 104 (by decide)) ?_ step32 tail
    rfl

  let q34 := advance q33 (b + 110#64) .x15 (upperWire m cid 5 <<< (16 : Nat))
  have fr34 : ProtectedFrame c.footprint c.p.start q34 :=
    frame_trans fr33 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc34 : q34.regs.get? .PC = some (b + 110#64) := read_put _ _ _
  have step33 : (retireDecoded executeSite 2 (instructionSites[33].2.2)).run q33 = .ok true q34 := by
    have nextPC : b + 108#64 + BitVec.ofNat 64 2 = b + 110#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q33 (instructionSites[33].2.2) (b + 108#64) 2 qpc33 .x15 (upperWire m cid 5 <<< (16 : Nat))
      (by decide)
    let stage := put q33 .nextPC (b + 110#64)
    have effect : (executeSite (instructionSites[33].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 (upperWire m cid 5 <<< (16 : Nat))) := by
      have regvalue : stage.regs.get? .x15 = some (upperWire m cid 5) := by
        simp [stage, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have value : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 5) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regvalue]
      change (execute_SHIFTIOP 16 (r 15) (r 15) .SLLI).run stage = _
      simp only [execute_SHIFTIOP, run_bind, run_pure]
      erw [value]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q34, nextPC] using step ready
  have edge33 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q34 events u) :
      Fetched c.p.target q33 (traceAt c 108 :: events) u := by
    refine fetchedAt c fr33 (row := instructionSites[33]) (List.getElem_mem (by decide))
      qpc33 (separate 108 (by decide)) (aligned 108 (by decide)) ?_ step33 tail
    rfl

  let q35 := advance q34 (b + 112#64) .x15 whole
  have fr35 : ProtectedFrame c.footprint c.p.start q35 :=
    frame_trans fr34 (frame_advance _ _ _ .x15 _ (by simp [ScratchRegister]))
  have qpc35 : q35.regs.get? .PC = some (b + 112#64) := read_put _ _ _
  have step34 : (retireDecoded executeSite 2 (instructionSites[34].2.2)).run q34 = .ok true q35 := by
    have nextPC : b + 110#64 + BitVec.ofNat 64 2 = b + 112#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q34 (instructionSites[34].2.2) (b + 110#64) 2 qpc34 .x15 whole
      (by decide)
    let stage := put q34 .nextPC (b + 112#64)
    have effect : (executeSite (instructionSites[34].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x15 whole) := by
      have regleft : stage.regs.get? .x15 = some (upperWire m cid 5 <<< (16 : Nat)) := by
        simp [stage, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have left : (rX_bits (r 15#5)).run stage = .ok (upperWire m cid 5 <<< (16 : Nat)) stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regleft]
      have regright : stage.regs.get? .x14 = some idx := by
        simp [stage, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have right : (rX_bits (r 14#5)).run stage = .ok idx stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x14 _ regright]
      change (execute_RTYPE (r 14) (r 15) (r 15) .OR).run stage = _
      simp only [execute_RTYPE, run_bind, run_pure]
      erw [left]
      dsimp only
      erw [right]
      rw [← packed]
      rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q35, nextPC] using step ready
  have edge34 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q35 events u) :
      Fetched c.p.target q34 (traceAt c 110 :: events) u := by
    refine fetchedAt c fr34 (row := instructionSites[34]) (List.getElem_mem (by decide))
      qpc34 (separate 110 (by decide)) (aligned 110 (by decide)) ?_ step34 tail
    rfl

  let q36 := advance q35 (b + 116#64) .x5 peer
  have fr36 : ProtectedFrame c.footprint c.p.start q36 :=
    frame_trans fr35 (frame_advance _ _ _ .x5 _ (by simp [ScratchRegister]))
  have qpc36 : q36.regs.get? .PC = some (b + 116#64) := read_put _ _ _
  have step35 (inside : idx.toNat < count.toNat) : (retireDecoded executeSite 4 (instructionSites[35].2.2)).run q35 = .ok true q36 := by
    have nextPC : b + 112#64 + BitVec.ofNat 64 4 = b + 116#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q35 (instructionSites[35].2.2) (b + 112#64) 4 qpc35 .x5 peer
      (by decide)
    let stage := put q35 .nextPC (b + 116#64)
    have effect : (executeSite (instructionSites[35].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x5 peer) := by
      have regpointer : stage.regs.get? .x17 = some slot := by
        simp [stage, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 17#5)).run stage = .ok slot stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x17 _ regpointer]
      have frame := frame_staged c fr35 (b + 116#64)
      have data := read_word c frame pointer (off := 96) (by simpa [cid, node] using slotRead inside 96 8 (Or.inr rfl) (by decide) (by decide)) (by exact word_address_align _ _ slotAligned (by decide))
      change (execute_LOAD 96 (r 17) (r 5) false 8).run stage = _
      apply execute_load stage _ 8 96 (r 17) (r 5) false _ (by decide)
      · simpa using data
      · rw [signed_word]
        rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q36, nextPC] using step ready
  have edge35 (inside : idx.toNat < count.toNat) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q36 events u) :
      Fetched c.p.target q35 (traceAt c 112 :: events) u := by
    refine fetchedAt c fr35 (row := instructionSites[35]) (List.getElem_mem (by decide))
      qpc35 (separate 112 (by decide)) (aligned 112 (by decide)) ?_ (step35 inside) tail
    have regseen : q35.regs.get? .x17 = some slot := by
      simp [q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 17#5)).run q35 = .ok slot q35 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q35 .x17 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q37 := flow q36 (b + 120#64)
  have fr37 : ProtectedFrame c.footprint c.p.start q37 :=
    frame_trans fr36 (frame_flow _ _ _)
  have qpc37 : q37.regs.get? .PC = some (b + 120#64) := read_put _ _ _
  have step36 (same : peer = whole) : (retireDecoded executeSite 4 (instructionSites[36].2.2)).run q36 = .ok true q37 := by
    let stage := put q36 .nextPC (b + 120#64)
    have staged := frame_staged c fr36 (b + 120#64)
    have atPC : stage.regs.get? .PC = some (b + 116#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc36
    have reglhs : stage.regs.get? .x15 = some whole := by
      simp [stage, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 15#5)).run stage = .ok whole stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ reglhs]
    have regrhs : stage.regs.get? .x5 = some peer := by
      simp [stage, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have rhs : (rX_bits (r 5#5)).run stage = .ok peer stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ regrhs]
    have dest : (b + 116#64) + sign_extend (m := 64) (16#13) = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 116#64) + sign_extend (m := 64) 16#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have effect := execute_branch stage (instructionSites[36].2.2) (b + 116#64) 16 (r 5) (r 15) .BNE
      rfl (by simp) whole peer atPC lhs rhs targetAligned (zca_of_frame staged c.misa)
    have fall : (b + 116#64) + BitVec.ofNat 64 4 = b + 120#64 := by simp [BitVec.add_assoc]
    have run : (executeSite (instructionSites[36].2.2)).run stage = .ok (.Retire_Success ()) stage := by
      simpa [condition, same] using effect
    have effect' : (executeSite (instructionSites[36].2.2)).run
        (put q36 .nextPC (b + 116#64 + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) (put q36 .nextPC (b + 116#64 + BitVec.ofNat 64 4)) := by
      simpa [stage, fall] using run
    simpa [q37, flow, fall] using retire_fallthrough q36 _ _ 4 qpc36 effect'
  have edge36 (same : peer = whole) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q37 events u) :
      Fetched c.p.target q36 (traceAt c 116 :: events) u := by
    refine fetchedAt c fr36 (row := instructionSites[36]) (List.getElem_mem (by decide))
      qpc36 (separate 116 (by decide)) (aligned 116 (by decide)) ?_ (step36 same) tail
    rfl

  let q38 := advance q37 (b + 124#64) .x5 phase
  have fr38 : ProtectedFrame c.footprint c.p.start q38 :=
    frame_trans fr37 (frame_advance _ _ _ .x5 _ (by simp [ScratchRegister]))
  have qpc38 : q38.regs.get? .PC = some (b + 124#64) := read_put _ _ _
  have step37 (inside : idx.toNat < count.toNat) : (retireDecoded executeSite 4 (instructionSites[37].2.2)).run q37 = .ok true q38 := by
    have nextPC : b + 120#64 + BitVec.ofNat 64 4 = b + 124#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q37 (instructionSites[37].2.2) (b + 120#64) 4 qpc37 .x5 phase
      (by decide)
    let stage := put q37 .nextPC (b + 124#64)
    have effect : (executeSite (instructionSites[37].2.2)).run stage =
        .ok (.Retire_Success ()) (put stage .x5 phase) := by
      have regpointer : stage.regs.get? .x17 = some slot := by
        simp [stage, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
      have pointer : (rX_bits (r 17#5)).run stage = .ok slot stage := by
        simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x17 _ regpointer]
      have frame := frame_staged c fr37 (b + 124#64)
      have data := read_word c frame pointer (off := 8) (by simpa [cid, node] using slotRead inside 8 8 (Or.inr rfl) (by decide) (by decide)) (by exact word_address_align _ _ slotAligned (by decide))
      change (execute_LOAD 8 (r 17) (r 5) false 8).run stage = _
      apply execute_load stage _ 8 8 (r 17) (r 5) false _ (by decide)
      · simpa using data
      · rw [signed_word]
        rfl
    have ready := effect
    simp only [stage, ← nextPC] at ready
    simpa [q38, nextPC] using step ready
  have edge37 (inside : idx.toNat < count.toNat) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q38 events u) :
      Fetched c.p.target q37 (traceAt c 120 :: events) u := by
    refine fetchedAt c fr37 (row := instructionSites[37]) (List.getElem_mem (by decide))
      qpc37 (separate 120 (by decide)) (aligned 120 (by decide)) ?_ (step37 inside) tail
    have regseen : q37.regs.get? .x17 = some slot := by
      simp [q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have seen : (rX_bits (r 17#5)).run q37 = .ok slot q37 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read q37 .x17 _ regseen]
    simp [traceAt, observe, instructionSites, expanded, key, publicView, data, b, observeAddress, seen, inputOff, slot, cid, node, m]

  let q39 := advance q38 (b + 126#64) .x6 5#64
  have fr39 : ProtectedFrame c.footprint c.p.start q39 :=
    frame_trans fr38 (frame_advance _ _ _ .x6 _ (by simp [ScratchRegister]))
  have qpc39 : q39.regs.get? .PC = some (b + 126#64) := read_put _ _ _
  have step38 : (retireDecoded executeSite 2 (instructionSites[38].2.2)).run q38 = .ok true q39 := by
    have nextPC : b + 124#64 + BitVec.ofNat 64 2 = b + 126#64 := by simp [BitVec.add_assoc]
    have step := retire_reg q38 (instructionSites[38].2.2) (b + 124#64) 2 qpc38 .x6 5#64
      (by decide)
    simpa [q39, nextPC] using step (by rfl)
  have edge38 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q39 events u) :
      Fetched c.p.target q38 (traceAt c 124 :: events) u := by
    refine fetchedAt c fr38 (row := instructionSites[38]) (List.getElem_mem (by decide))
      qpc38 (separate 124 (by decide)) (aligned 124 (by decide)) ?_ step38 tail
    rfl

  let q40 := flow q39 (b + 130#64)
  have fr40 : ProtectedFrame c.footprint c.p.start q40 :=
    frame_trans fr39 (frame_flow _ _ _)
  have qpc40 : q40.regs.get? .PC = some (b + 130#64) := read_put _ _ _
  have step39 (done : phase ≠ 5#64) : (retireDecoded executeSite 4 (instructionSites[39].2.2)).run q39 = .ok true q40 := by
    let stage := put q39 .nextPC (b + 130#64)
    have staged := frame_staged c fr39 (b + 130#64)
    have atPC : stage.regs.get? .PC = some (b + 126#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc39
    have reglhs : stage.regs.get? .x5 = some phase := by
      simp [stage, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 5#5)).run stage = .ok phase stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ reglhs]
    have regrhs : stage.regs.get? .x6 = some (5#64) := by
      simp [stage, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have rhs : (rX_bits (r 6#5)).run stage = .ok (5#64) stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x6 _ regrhs]
    have dest : (b + 126#64) + sign_extend (m := 64) (6#13) = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 126#64) + sign_extend (m := 64) 6#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have effect := execute_branch stage (instructionSites[39].2.2) (b + 126#64) 6 (r 6) (r 5) .BEQ
      rfl (by simp) phase (5#64) atPC lhs rhs targetAligned (zca_of_frame staged c.misa)
    have fall : (b + 126#64) + BitVec.ofNat 64 4 = b + 130#64 := by simp [BitVec.add_assoc]
    have run : (executeSite (instructionSites[39].2.2)).run stage = .ok (.Retire_Success ()) stage := by
      simpa [condition, done] using effect
    have effect' : (executeSite (instructionSites[39].2.2)).run
        (put q39 .nextPC (b + 126#64 + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) (put q39 .nextPC (b + 126#64 + BitVec.ofNat 64 4)) := by
      simpa [stage, fall] using run
    simpa [q40, flow, fall] using retire_fallthrough q39 _ _ 4 qpc39 effect'
  have edge39 (done : phase ≠ 5#64) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q40 events u) :
      Fetched c.p.target q39 (traceAt c 126 :: events) u := by
    refine fetchedAt c fr39 (row := instructionSites[39]) (List.getElem_mem (by decide))
      qpc39 (separate 126 (by decide)) (aligned 126 (by decide)) ?_ (step39 done) tail
    rfl

  let q41 := jump q40 (b + 132#64) (b + 134#64)
  have fr41 : ProtectedFrame c.footprint c.p.start q41 :=
    frame_trans fr40 (frame_jump _ _ _ _)
  have qpc41 : q41.regs.get? .PC = some (b + 134#64) := read_put _ _ _
  have step40 : (retireDecoded executeSite 2 (instructionSites[40].2.2)).run q40 = .ok true q41 := by
    let stage := put q40 .nextPC (b + 132#64)
    have staged := frame_staged c fr40 (b + 132#64)
    have atPC : stage.regs.get? .PC = some (b + 130#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc40
    have dest : (b + 130#64) + sign_extend (m := 64) (2#11 +++ 0#1) = b + 134#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 130#64) + sign_extend (m := 64) (2#11 +++ 0#1)) 0 = 0#1 := by
      rw [dest]
      exact aligned 134 (by decide)
    have effect : (executeSite (instructionSites[40].2.2)).run
        (put q40 .nextPC (b + 130#64 + BitVec.ofNat 64 2)) =
        .ok (.Retire_Success ()) (put (put q40 .nextPC
          (b + 130#64 + BitVec.ofNat 64 2)) .nextPC (b + 134#64)) := by
      simpa [stage, dest, BitVec.add_assoc] using execute_j stage _ _ atPC (read_put _ _ _)
        targetAligned (zca_of_frame staged c.misa)
    simpa [q41, BitVec.add_assoc] using retire_jump q40 _ _ (b + 134#64) 2 qpc40 effect
  have edge40 {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target q41 events u) :
      Fetched c.p.target q40 (traceAt c 130 :: events) u := by
    refine fetchedAt c fr40 (row := instructionSites[40]) (List.getElem_mem (by decide))
      qpc40 (separate 130 (by decide)) (aligned 130 (by decide)) ?_ step40 tail
    rfl

  let miss8 := jump q8 (b + 28#64) (b + 132#64)
  have missFrame8 : ProtectedFrame c.footprint c.p.start miss8 :=
    frame_trans fr8 (frame_jump _ _ _ _)
  have missPC8 : miss8.regs.get? .PC = some (b + 132#64) := read_put _ _ _
  have taken8 (range : count.toNat ≤ idx.toNat) :
      (retireDecoded executeSite 4 (instructionSites[8].2.2)).run q8 = .ok true miss8 := by
    let stage := put q8 .nextPC (b + 28#64)
    have frame := frame_staged c fr8 (b + 28#64)
    have atPC : stage.regs.get? .PC = some (b + 24#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc8
    have reglhs : stage.regs.get? .x14 = some idx := by
      simp [stage, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 14#5)).run stage = .ok idx stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x14 _ reglhs]
    have regrhs : stage.regs.get? .x15 = some count := by
      simp [stage, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have rhs : (rX_bits (r 15#5)).run stage = .ok count stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ regrhs]
    have dest : (b + 24#64) + sign_extend (m := 64) 108#13 = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 24#64) + sign_extend (m := 64) 108#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have result := execute_branch stage (instructionSites[8].2.2) (b + 24#64) 108 (r 15) (r 14) .BGEU
      rfl (by simp) idx count atPC lhs rhs targetAligned (zca_of_frame frame c.misa)
    have effect : (executeSite (instructionSites[8].2.2)).run
        (put q8 .nextPC (b + 24#64 + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) (put (put q8 .nextPC
          (b + 24#64 + BitVec.ofNat 64 4)) .nextPC (b + 132#64)) := by
      simpa [stage, dest, condition, range, BitVec.add_assoc] using result
    simpa [miss8, BitVec.add_assoc] using retire_jump q8 _ _ (b + 132#64) 4 qpc8 effect
  have takenEdge8 (range : count.toNat ≤ idx.toNat) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target miss8 events u) :
      Fetched c.p.target q8 (traceAt c 24 :: events) u := by
    exact fetchedAt c fr8 (row := instructionSites[8]) (List.getElem_mem (by decide))
      qpc8 (separate 24 (by decide)) (aligned 24 (by decide)) rfl (taken8 range) tail
  let miss16 := jump q16 (b + 54#64) (b + 132#64)
  have missFrame16 : ProtectedFrame c.footprint c.p.start miss16 :=
    frame_trans fr16 (frame_jump _ _ _ _)
  have missPC16 : miss16.regs.get? .PC = some (b + 132#64) := read_put _ _ _
  have taken16 (isUnused : used = 0#32) :
      (retireDecoded executeSite 2 (instructionSites[16].2.2)).run q16 = .ok true miss16 := by
    let stage := put q16 .nextPC (b + 54#64)
    have frame := frame_staged c fr16 (b + 54#64)
    have atPC : stage.regs.get? .PC = some (b + 52#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc16
    have reglhs : stage.regs.get? .x15 = some (used.setWidth 64) := by
      simp [stage, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 15#5)).run stage = .ok (used.setWidth 64) stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ reglhs]
    have rhs : (rX_bits (r 0#5)).run stage = .ok (0#64) stage := rfl
    have dest : (b + 52#64) + sign_extend (m := 64) 80#13 = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 52#64) + sign_extend (m := 64) 80#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have result := execute_branch stage (instructionSites[16].2.2) (b + 52#64) 80 (r 0) (r 15) .BEQ
      rfl (by simp) (used.setWidth 64) (0#64) atPC lhs rhs targetAligned (zca_of_frame frame c.misa)
    have effect : (executeSite (instructionSites[16].2.2)).run
        (put q16 .nextPC (b + 52#64 + BitVec.ofNat 64 2)) =
        .ok (.Retire_Success ()) (put (put q16 .nextPC
          (b + 52#64 + BitVec.ofNat 64 2)) .nextPC (b + 132#64)) := by
      simpa [stage, dest, condition, isUnused, BitVec.add_assoc] using result
    simpa [miss16, BitVec.add_assoc] using retire_jump q16 _ _ (b + 132#64) 2 qpc16 effect
  have takenEdge16 (isUnused : used = 0#32) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target miss16 events u) :
      Fetched c.p.target q16 (traceAt c 52 :: events) u := by
    exact fetchedAt c fr16 (row := instructionSites[16]) (List.getElem_mem (by decide))
      qpc16 (separate 52 (by decide)) (aligned 52 (by decide)) rfl (taken16 isUnused) tail
  let miss36 := jump q36 (b + 120#64) (b + 132#64)
  have missFrame36 : ProtectedFrame c.footprint c.p.start miss36 :=
    frame_trans fr36 (frame_jump _ _ _ _)
  have missPC36 : miss36.regs.get? .PC = some (b + 132#64) := read_put _ _ _
  have taken36 (different : peer ≠ whole) :
      (retireDecoded executeSite 4 (instructionSites[36].2.2)).run q36 = .ok true miss36 := by
    let stage := put q36 .nextPC (b + 120#64)
    have frame := frame_staged c fr36 (b + 120#64)
    have atPC : stage.regs.get? .PC = some (b + 116#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc36
    have reglhs : stage.regs.get? .x15 = some whole := by
      simp [stage, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 15#5)).run stage = .ok whole stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x15 _ reglhs]
    have regrhs : stage.regs.get? .x5 = some peer := by
      simp [stage, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have rhs : (rX_bits (r 5#5)).run stage = .ok peer stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ regrhs]
    have dest : (b + 116#64) + sign_extend (m := 64) 16#13 = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 116#64) + sign_extend (m := 64) 16#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have result := execute_branch stage (instructionSites[36].2.2) (b + 116#64) 16 (r 5) (r 15) .BNE
      rfl (by simp) whole peer atPC lhs rhs targetAligned (zca_of_frame frame c.misa)
    have effect : (executeSite (instructionSites[36].2.2)).run
        (put q36 .nextPC (b + 116#64 + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) (put (put q36 .nextPC
          (b + 116#64 + BitVec.ofNat 64 4)) .nextPC (b + 132#64)) := by
      simpa [stage, dest, condition, Ne.symm different, BitVec.add_assoc] using result
    simpa [miss36, BitVec.add_assoc] using retire_jump q36 _ _ (b + 132#64) 4 qpc36 effect
  have takenEdge36 (different : peer ≠ whole) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target miss36 events u) :
      Fetched c.p.target q36 (traceAt c 116 :: events) u := by
    exact fetchedAt c fr36 (row := instructionSites[36]) (List.getElem_mem (by decide))
      qpc36 (separate 116 (by decide)) (aligned 116 (by decide)) rfl (taken36 different) tail
  let miss39 := jump q39 (b + 130#64) (b + 132#64)
  have missFrame39 : ProtectedFrame c.footprint c.p.start miss39 :=
    frame_trans fr39 (frame_jump _ _ _ _)
  have missPC39 : miss39.regs.get? .PC = some (b + 132#64) := read_put _ _ _
  have taken39 (dead : phase = 5#64) :
      (retireDecoded executeSite 4 (instructionSites[39].2.2)).run q39 = .ok true miss39 := by
    let stage := put q39 .nextPC (b + 130#64)
    have frame := frame_staged c fr39 (b + 130#64)
    have atPC : stage.regs.get? .PC = some (b + 126#64) := by
      simpa only [stage, read_put_other _ .nextPC .PC _ (by decide)] using qpc39
    have reglhs : stage.regs.get? .x5 = some phase := by
      simp [stage, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have lhs : (rX_bits (r 5#5)).run stage = .ok phase stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x5 _ reglhs]
    have regrhs : stage.regs.get? .x6 = some (5#64) := by
      simp [stage, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert, c.lengthReg, c.cidReg, c.nodeReg, cid, node]
    have rhs : (rX_bits (r 6#5)).run stage = .ok (5#64) stage := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read stage .x6 _ regrhs]
    have dest : (b + 126#64) + sign_extend (m := 64) 6#13 = b + 132#64 := by
      simp [BitVec.add_assoc, sign_extend, Sail.BitVec.signExtend]
    have targetAligned : Sail.BitVec.access ((b + 126#64) + sign_extend (m := 64) 6#13) 0 = 0#1 := by
      rw [dest]
      exact aligned 132 (by decide)
    have result := execute_branch stage (instructionSites[39].2.2) (b + 126#64) 6 (r 6) (r 5) .BEQ
      rfl (by simp) phase (5#64) atPC lhs rhs targetAligned (zca_of_frame frame c.misa)
    have effect : (executeSite (instructionSites[39].2.2)).run
        (put q39 .nextPC (b + 126#64 + BitVec.ofNat 64 4)) =
        .ok (.Retire_Success ()) (put (put q39 .nextPC
          (b + 126#64 + BitVec.ofNat 64 4)) .nextPC (b + 132#64)) := by
      simpa [stage, dest, condition, dead, BitVec.add_assoc] using result
    simpa [miss39, BitVec.add_assoc] using retire_jump q39 _ _ (b + 132#64) 4 qpc39 effect
  have takenEdge39 (dead : phase = 5#64) {events : List Registered.TraceEvent} {u : RAMMachine}
      (tail : Fetched c.p.target miss39 events u) :
      Fetched c.p.target q39 (traceAt c 126 :: events) u := by
    exact fetchedAt c fr39 (row := instructionSites[39]) (List.getElem_mem (by decide))
      qpc39 (separate 126 (by decide)) (aligned 126 (by decide)) rfl (taken39 dead) tail

  have missTail (q : RAMMachine)
      (pc : q.regs.get? .PC = some (b + 132#64))
      (frame : ProtectedFrame c.footprint c.p.start q)
      (mem : q.mem = s.machine.mem)
      (kept : ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
        reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        q.regs.get? reg = s.machine.regs.get? reg)
      (ptr : q.regs.get? .x13 = some c.p.output)
      (answer : (registered.input s).answer = 0) :
      ∃ t, Fetched c.p.target q [traceAt c 132, traceAt c 134, traceAt c 138, traceAt c 140] t.machine ∧
        t.context = s.context ∧ registered.Output s t ∧ registered.returned load s t ∧
        registered.status t = some 0 := by
    let next := advance q (b + 134#64) .x16 0#64
    have step : (retireDecoded executeSite 2 (.C_LI (0, r 16))).run q = .ok true next := by
      have retires := retire_reg q (.C_LI (0, r 16)) (b + 132#64) 2 pc .x16 0#64 (by decide) (by rfl)
      simpa [next, BitVec.add_assoc] using retires
    have nextPC : next.regs.get? .PC = some (b + 134#64) := read_put _ _ _
    have nextFrame := frame_trans frame (frame_advance _ q (b + 134#64) .x16 0#64 (by simp [ScratchRegister]))
    have nextMem : next.mem = s.machine.mem := mem
    have nextKept : ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
        reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        next.regs.get? reg = s.machine.regs.get? reg := by
      intro reg p np a f g x y z w
      simpa [next, advance, put, Std.ExtDHashMap.get?_insert, Ne.symm p, Ne.symm np, Ne.symm z] using kept reg p np a f g x y z w
    have nextPtr : next.regs.get? .x13 = some c.p.output := by
      simpa [next, advance, read_put_other] using ptr
    have nextData : next.regs.get? .x16 = some 0#64 := by
      simp [next, advance, read_put_other, read_put]
    obtain ⟨t, tail, same, out, returned, status⟩ :=
      exit_replay load s e next 0 nextPC nextFrame nextMem nextKept nextPtr nextData answer
    exact ⟨t, fetchedAt c frame (row := instructionSites[41]) (List.getElem_mem (by decide))
      pc (separate 132 (by decide)) (aligned 132 (by decide)) rfl step tail,
      same, out, returned, status⟩
  have inEq : registered.input s = input c.p m := rfl
  have hl : (key c.p c.mapping).lengthValue = 8#64 := length8
  have hi : (key c.p c.mapping).indexValue = idx.toNat := inputIndex
  have hc : (key c.p c.mapping).count = count.toNat := rfl
  by_cases inside : idx.toNat < count.toNat
  · have inRange : ¬ count.toNat ≤ idx.toNat := Nat.not_le.mpr inside
    have hslot := selected inside
    have usedKey : (key c.p c.mapping).used = (used != 0#32) := by
      change ((input c.p m).slot.used != 0#32) = _
      rw [hslot]
    have equalKey : (key c.p c.mapping).equal = decide (peer = whole) := by
      change decide ((input c.p m).slot.id = cidBytes (input c.p m).cid) = _
      rw [hslot, inputCid]
      simp [sameBytes]
    have doneKey : (key c.p c.mapping).done = (phase == 5#64) := by
      change ((input c.p m).slot.state == doneState) = _
      rw [hslot]
      rfl
    by_cases nonzero : used ≠ 0#32
    · by_cases same : peer = whole
      · by_cases live : phase ≠ 5#64
        · have answer : (registered.input s).answer = off := by
            rw [inEq, answer_eq]
            simp [inputLen, clen, inputIndex, inputCount, inside, hslot, inputCid, sameBytes, doneState, nonzero, same, live, inputOff]
          have mem : q41.mem = s.machine.mem := by
            rw [e.initial]
            rfl
          have kept : ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
              reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
              q41.regs.get? reg = s.machine.regs.get? reg := by
            intro reg pc np a f g x y z w
            rw [e.initial]
            simp [q41, q40, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert,
              Ne.symm pc, Ne.symm np, Ne.symm a, Ne.symm f, Ne.symm g, Ne.symm x, Ne.symm y, Ne.symm z, Ne.symm w, c]
          have ptr : q41.regs.get? .x13 = some c.p.output := by
            simp [q41, q40, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, read_put_other, c.outputReg]
          have value : q41.regs.get? .x16 = some off := by
            simp [q41, q40, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25,
              q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, advance, flow, jump, read_put_other, read_put]
          obtain ⟨t, tail, sameContext, out, returned, status⟩ :=
            exit_replay load s e q41 off qpc41 fr41 mem kept ptr value answer
          have schedule : reached .linuxRV (key c.p c.mapping) =
              [(0,2), (2,2), (4,4), (8,4), (12,4), (16,2), (18,2), (20,4), (24,4),
              (28,4), (32,4), (36,4), (40,2), (42,2), (44,4), (48,4), (52,2), (54,4),
              (58,4), (62,2), (64,4), (68,4), (72,2), (74,4), (78,4), (82,2), (84,4),
              (88,4), (92,2), (94,4), (98,4), (102,2), (104,4), (108,2), (110,2), (112,4),
              (116,4), (120,4), (124,2), (126,4), (130,2), (134,4), (138,2), (140,2)] := by
            simp [reached, sites, missAt, path, hl, hi, hc, inRange, usedKey, equalKey, doneKey, nonzero, same, live]
          refine ⟨t, ⟨sameContext, ?_⟩, out, returned, status⟩
          rw [e.initial]
          change Fetched c.p.target q0 (trace .linuxRV (key c.p c.mapping)) t.machine
          simp only [trace, schedule, List.map_cons, List.map_nil]
          apply edge0
          apply edge1
          apply edge2
          apply edge3
          apply edge4
          apply edge5
          apply edge6
          apply edge7
          apply edge8 inside
          apply edge9
          apply edge10
          apply edge11
          apply edge12
          apply edge13
          apply edge14
          apply edge15 inside
          apply edge16 nonzero
          apply edge17
          apply edge18
          apply edge19
          apply edge20
          apply edge21
          apply edge22
          apply edge23
          apply edge24
          apply edge25
          apply edge26
          apply edge27
          apply edge28
          apply edge29
          apply edge30
          apply edge31
          apply edge32
          apply edge33
          apply edge34
          apply edge35 inside
          apply edge36 same
          apply edge37 inside
          apply edge38
          apply edge39 live
          apply edge40
          exact tail
        · have dead : phase = 5#64 := Classical.byContradiction live
          have answer : (registered.input s).answer = 0 := by
            rw [inEq, answer_eq]
            simp [inputLen, clen, inputIndex, inputCount, inside, hslot, inputCid, sameBytes, doneState, nonzero, same, live]
          have mem : miss39.mem = s.machine.mem := by
            rw [e.initial]
            rfl
          have kept : ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
              reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
              miss39.regs.get? reg = s.machine.regs.get? reg := by
            intro reg pc np a f g x y z w
            rw [e.initial]
            simp [miss39, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert,
              Ne.symm pc, Ne.symm np, Ne.symm a, Ne.symm f, Ne.symm g, Ne.symm x, Ne.symm y, Ne.symm z, Ne.symm w, c]
          have ptr : miss39.regs.get? .x13 = some c.p.output := by
            simp [miss39, q39, q38, q37, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, read_put_other, c.outputReg]
          obtain ⟨t, tail, sameContext, out, returned, status⟩ :=
            missTail miss39 missPC39 missFrame39 mem kept ptr answer
          have schedule : reached .linuxRV (key c.p c.mapping) =
              [(0,2), (2,2), (4,4), (8,4), (12,4), (16,2), (18,2), (20,4), (24,4),
              (28,4), (32,4), (36,4), (40,2), (42,2), (44,4), (48,4), (52,2), (54,4),
              (58,4), (62,2), (64,4), (68,4), (72,2), (74,4), (78,4), (82,2), (84,4),
              (88,4), (92,2), (94,4), (98,4), (102,2), (104,4), (108,2), (110,2), (112,4),
              (116,4), (120,4), (124,2), (126,4), (132,2), (134,4), (138,2), (140,2)] := by
            simp [reached, sites, missAt, path, hl, hi, hc, inRange, usedKey, equalKey, doneKey, nonzero, same, dead]
          refine ⟨t, ⟨sameContext, ?_⟩, out, returned, status⟩
          rw [e.initial]
          change Fetched c.p.target q0 (trace .linuxRV (key c.p c.mapping)) t.machine
          simp only [trace, schedule, List.map_cons, List.map_nil]
          apply edge0
          apply edge1
          apply edge2
          apply edge3
          apply edge4
          apply edge5
          apply edge6
          apply edge7
          apply edge8 inside
          apply edge9
          apply edge10
          apply edge11
          apply edge12
          apply edge13
          apply edge14
          apply edge15 inside
          apply edge16 nonzero
          apply edge17
          apply edge18
          apply edge19
          apply edge20
          apply edge21
          apply edge22
          apply edge23
          apply edge24
          apply edge25
          apply edge26
          apply edge27
          apply edge28
          apply edge29
          apply edge30
          apply edge31
          apply edge32
          apply edge33
          apply edge34
          apply edge35 inside
          apply edge36 same
          apply edge37 inside
          apply edge38
          exact takenEdge39 dead tail
      · have answer : (registered.input s).answer = 0 := by
          rw [inEq, answer_eq]
          simp [inputLen, clen, inputIndex, inputCount, inside, hslot, inputCid, sameBytes, doneState, nonzero, same]
        have mem : miss36.mem = s.machine.mem := by
          rw [e.initial]
          rfl
        have kept : ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
            reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
            miss36.regs.get? reg = s.machine.regs.get? reg := by
          intro reg pc np a f g x y z w
          rw [e.initial]
          simp [miss36, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert,
            Ne.symm pc, Ne.symm np, Ne.symm a, Ne.symm f, Ne.symm g, Ne.symm x, Ne.symm y, Ne.symm z, Ne.symm w, c]
        have ptr : miss36.regs.get? .x13 = some c.p.output := by
          simp [miss36, q36, q35, q34, q33, q32, q31, q30, q29, q28, q27, q26, q25, q24, q23, q22, q21, q20, q19, q18, q17, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, read_put_other, c.outputReg]
        obtain ⟨t, tail, sameContext, out, returned, status⟩ :=
          missTail miss36 missPC36 missFrame36 mem kept ptr answer
        have schedule : reached .linuxRV (key c.p c.mapping) =
            [(0,2), (2,2), (4,4), (8,4), (12,4), (16,2), (18,2), (20,4), (24,4),
            (28,4), (32,4), (36,4), (40,2), (42,2), (44,4), (48,4), (52,2), (54,4),
            (58,4), (62,2), (64,4), (68,4), (72,2), (74,4), (78,4), (82,2), (84,4),
            (88,4), (92,2), (94,4), (98,4), (102,2), (104,4), (108,2), (110,2), (112,4),
            (116,4), (132,2), (134,4), (138,2), (140,2)] := by
          simp [reached, sites, missAt, path, hl, hi, hc, inRange, usedKey, equalKey, nonzero, same]
        refine ⟨t, ⟨sameContext, ?_⟩, out, returned, status⟩
        rw [e.initial]
        change Fetched c.p.target q0 (trace .linuxRV (key c.p c.mapping)) t.machine
        simp only [trace, schedule, List.map_cons, List.map_nil]
        apply edge0
        apply edge1
        apply edge2
        apply edge3
        apply edge4
        apply edge5
        apply edge6
        apply edge7
        apply edge8 inside
        apply edge9
        apply edge10
        apply edge11
        apply edge12
        apply edge13
        apply edge14
        apply edge15 inside
        apply edge16 nonzero
        apply edge17
        apply edge18
        apply edge19
        apply edge20
        apply edge21
        apply edge22
        apply edge23
        apply edge24
        apply edge25
        apply edge26
        apply edge27
        apply edge28
        apply edge29
        apply edge30
        apply edge31
        apply edge32
        apply edge33
        apply edge34
        apply edge35 inside
        exact takenEdge36 (same) tail
    · have unused : used = 0#32 := Classical.byContradiction nonzero
      have answer : (registered.input s).answer = 0 := by
        rw [inEq, answer_eq]
        simp [inputLen, clen, inputIndex, inputCount, inside, hslot, inputCid, sameBytes, doneState, nonzero]
      have mem : miss16.mem = s.machine.mem := by
        rw [e.initial]
        rfl
      have kept : ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
          reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
          miss16.regs.get? reg = s.machine.regs.get? reg := by
        intro reg pc np a f g x y z w
        rw [e.initial]
        simp [miss16, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert,
          Ne.symm pc, Ne.symm np, Ne.symm a, Ne.symm f, Ne.symm g, Ne.symm x, Ne.symm y, Ne.symm z, Ne.symm w, c]
      have ptr : miss16.regs.get? .x13 = some c.p.output := by
        simp [miss16, q16, q15, q14, q13, q12, q11, q10, q9, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, read_put_other, c.outputReg]
      obtain ⟨t, tail, sameContext, out, returned, status⟩ :=
        missTail miss16 missPC16 missFrame16 mem kept ptr answer
      have schedule : reached .linuxRV (key c.p c.mapping) =
          [(0,2), (2,2), (4,4), (8,4), (12,4), (16,2), (18,2), (20,4), (24,4),
          (28,4), (32,4), (36,4), (40,2), (42,2), (44,4), (48,4), (52,2), (132,2),
          (134,4), (138,2), (140,2)] := by
        simp [reached, sites, missAt, path, hl, hi, hc, inRange, usedKey, unused]
      refine ⟨t, ⟨sameContext, ?_⟩, out, returned, status⟩
      rw [e.initial]
      change Fetched c.p.target q0 (trace .linuxRV (key c.p c.mapping)) t.machine
      simp only [trace, schedule, List.map_cons, List.map_nil]
      apply edge0
      apply edge1
      apply edge2
      apply edge3
      apply edge4
      apply edge5
      apply edge6
      apply edge7
      apply edge8 inside
      apply edge9
      apply edge10
      apply edge11
      apply edge12
      apply edge13
      apply edge14
      apply edge15 inside
      exact takenEdge16 unused tail
  · have answer : (registered.input s).answer = 0 := by
      rw [inEq, answer_eq]
      simp [inputLen, clen, inputIndex, inputCount, inside]
    have mem : miss8.mem = s.machine.mem := by
      rw [e.initial]
      rfl
    have kept : ∀ reg : Register, reg ≠ .PC → reg ≠ .nextPC → reg ≠ .x10 → reg ≠ .x5 → reg ≠ .x6 →
        reg ≠ .x14 → reg ≠ .x15 → reg ≠ .x16 → reg ≠ .x17 →
        miss8.regs.get? reg = s.machine.regs.get? reg := by
      intro reg pc np a f g x y z w
      rw [e.initial]
      simp [miss8, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, put, Std.ExtDHashMap.get?_insert,
        Ne.symm pc, Ne.symm np, Ne.symm a, Ne.symm f, Ne.symm g, Ne.symm x, Ne.symm y, Ne.symm z, Ne.symm w, c]
    have ptr : miss8.regs.get? .x13 = some c.p.output := by
      simp [miss8, q8, q7, q6, q5, q4, q3, q2, q1, q0, advance, flow, jump, read_put_other, c.outputReg]
    obtain ⟨t, tail, sameContext, out, returned, status⟩ :=
      missTail miss8 missPC8 missFrame8 mem kept ptr answer
    have schedule : reached .linuxRV (key c.p c.mapping) =
        [(0,2), (2,2), (4,4), (8,4), (12,4), (16,2), (18,2), (20,4), (24,4),
        (132,2), (134,4), (138,2), (140,2)] := by
      simp [reached, sites, missAt, path, hl, hi, hc, show count.toNat ≤ idx.toNat from Nat.le_of_not_gt inside]
    refine ⟨t, ⟨sameContext, ?_⟩, out, returned, status⟩
    rw [e.initial]
    change Fetched c.p.target q0 (trace .linuxRV (key c.p c.mapping)) t.machine
    simp only [trace, schedule, List.map_cons, List.map_nil]
    apply edge0
    apply edge1
    apply edge2
    apply edge3
    apply edge4
    apply edge5
    apply edge6
    apply edge7
    exact takenEdge8 (Nat.le_of_not_gt inside) tail

theorem linux_equal : LinuxExpected := by
  apply equal_from_fetched
  · intro load s e
    by_cases length8 : (registered.input s).length = 8#64
    · exact replay_valid_length load s e length8
    · exact replay_wrong_length load s e length8
  · intro load s left right a b ha hb
    obtain ⟨hca, ha⟩ := ha
    obtain ⟨hcb, hb⟩ := hb
    obtain ⟨sameMachine, sameTrace⟩ := fetched_unique ha hb
    exact ⟨by cases a; cases b; simp_all, sameTrace⟩
  · intro load s e
    apply footprint_from_layout _ _ e.layout
    exact offset_from_table _ s.context.tablePosition

#print axioms linux_equal

end Quic.ConnFind.RISCV64

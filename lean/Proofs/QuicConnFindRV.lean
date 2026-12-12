import Proofs.QuicConnFindRVFetch
import Proofs.QuicConnFindReference
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.ConnFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.Put24.Contract (Profile Load)
open Quic.StreamFind.RISCV64 (Encoding encodingBytes)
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

end Quic.ConnFind.RISCV64


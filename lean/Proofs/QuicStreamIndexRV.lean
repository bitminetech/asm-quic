import Expected.QuicStreamIndexRV
import Proofs.QuicStreamIndexContract
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.StreamIndex.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered

private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6194).run s = .ok (.C_LD (0, cr 3, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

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

private theorem decode10 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (encdec_backwards 0x02f686b3).run s = .ok (.MUL (r 15, r 13, r 13, mulOp)) s := by
  obtain ⟨mul, zmmul⟩ := executableFeatures s misa
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, mul, zmmul,
      show Sail.BitVec.extractLsb (0x02f686b3 : BitVec 32) 14 12 = (0 : BitVec 3) by decide,
      decodeMul s 0 (Or.inl rfl), ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6118).run s = .ok (.C_LD (0, cr 2, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8e99).run s = .ok (.C_SUB (cr 5, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode6 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x000ba7b7).run s = .ok (.UTYPE (186, r 15, .LUI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x2e978793).run s = .ok (.ITYPE (745, r 15, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, feature, ↓reduceIte]
  rfl

private theorem decode14 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x82f1).run s = .ok (.C_SRLI (28, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe214).run s = .ok (.C_SD (0, cr 4, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode18 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, feature, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_index (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 11) (r 13) false 8).run s =
      .ok (.Retire_Success ()) (put s .x13 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_table (s : RAMMachine) (data : BitVec 64)
    (read : (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s = .ok (.Ok data) s) :
    (execute_LOAD 0 (r 10) (r 14) false 8).run s =
      .ok (.Retire_Success ()) (put s .x14 data) := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits _ (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  rfl

private theorem execute_store64 (s t : RAMMachine) (data : BitVec 64)
    (read : (rX_bits (r 13)).run s = .ok data s)
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 13) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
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
    (source : s.regs.get? .x13 = some data) :
    (execute_STORE 0 (r 13) (r 12) 8).run s =
      .ok (.Retire_Success ()) (Quic.RISCV64.WordRAM.patchWord s physical data) := by
  have rp : (rX_bits (r 12)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 address pointer]
  have rd : (rX_bits (r 13)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 data source]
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



def advance (s : RAMMachine) (pc : Address) (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (put s .nextPC pc) reg value) .PC pc

def delta (p : CallState) : Address := p.index - p.table
def value (p : CallState) : Address := (delta p * 762601) >>> (28 : Nat)
def call1 (p : CallState) := advance p.entry (p.pc + 2) .x13 p.index
def call2 (p : CallState) := advance (call1 p) (p.pc + 4) .x14 p.table
def call3 (p : CallState) := advance (call2 p) (p.pc + 6) .x13 (delta p)
def call4 (p : CallState) := advance (call3 p) (p.pc + 10) .x15 761856
def call5 (p : CallState) := advance (call4 p) (p.pc + 14) .x15 762601
def call6 (p : CallState) := advance (call5 p) (p.pc + 18) .x13 (delta p * 762601)
def call7 (p : CallState) := advance (call6 p) (p.pc + 20) .x13 (value p)
def call8 (p : CallState) := put (patchWord
  (put (call7 p) .nextPC (p.pc + 22)) p.physical (value p)) .PC (p.pc + 22)
def call9 (p : CallState) := advance (call8 p) (p.pc + 24) .x10 0
def call10 (p : CallState) := put (put (put (call9 p) .nextPC (p.pc + 26))
  .nextPC p.target) .PC p.target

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

private theorem frame1 (c : Context) : ProtectedFrame c.footprint c.p.entry (call1 c.p) :=
  frame_advance _ _ _ _ _ (by simp [ScratchRegister])

private theorem frame2 (c : Context) : ProtectedFrame c.footprint c.p.entry (call2 c.p) :=
  frame_trans (frame1 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame3 (c : Context) : ProtectedFrame c.footprint c.p.entry (call3 c.p) :=
  frame_trans (frame2 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame4 (c : Context) : ProtectedFrame c.footprint c.p.entry (call4 c.p) :=
  frame_trans (frame3 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame5 (c : Context) : ProtectedFrame c.footprint c.p.entry (call5 c.p) :=
  frame_trans (frame4 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame6 (c : Context) : ProtectedFrame c.footprint c.p.entry (call6 c.p) :=
  frame_trans (frame5 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame7 (c : Context) : ProtectedFrame c.footprint c.p.entry (call7 c.p) :=
  frame_trans (frame6 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

private theorem frame8 (c : Context) : ProtectedFrame c.footprint c.p.entry (call8 c.p) := by
  unfold call8
  exact frame_trans (frameStage c (frame7 c) _)
    (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem frame9 (c : Context) : ProtectedFrame c.footprint c.p.entry (call9 c.p) :=
  frame_trans (frame8 c) (frame_advance _ _ _ _ _ (by simp [ScratchRegister]))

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

private theorem input_word (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x11 = some c.p.indexPtr) :
    (vmem_read (r 11) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping c.p.indexPtr 8)) s := by
  have source : (rX_bits (r 11)).run s = .ok c.p.indexPtr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ pointer]
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.loadScope c.load
  have unm := c.platform.transformLoad _ _ _ frame.1 c.unmasked
  have read := registerWordRead (r 11) source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using ram)
    (by simpa using c.inputAligned)
  simpa using read

private theorem table_word (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pointer : s.regs.get? .x10 = some c.p.tablePtr) :
    (vmem_read (r 10) 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping c.p.tablePtr 8)) s := by
  have source : (rX_bits (r 10)).run s = .ok c.p.tablePtr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ pointer]
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.tableScope c.tableLoad
  have unm := c.platform.transformLoad _ _ _ frame.1 c.tableUnmasked
  have read := registerWordRead (r 10) source (off := 0)
    (by simpa using unm) status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) (by simpa using ram)
    (by simpa using c.tableAligned)
  simpa using read

theorem step1 (c : Context) :
    (retireFetched executeSite).run c.p.entry = .ok true (call1 c.p) := by
  have fetched : (fetch ()).run c.p.entry = .ok (.F_RVC 0x6194) c.p.entry := by
    rw [fetch_at c 0 (by decide) (frame_refl _ _) (by simpa using c.pc)]
    rfl
  let staged := put c.p.entry .nextPC (c.p.pc + 2)
  have reg11 : staged.regs.get? .x11 = some c.p.indexPtr := by
    simp [staged, put, Std.ExtDHashMap.get?_insert, c.indexReg]
  have read := input_word c (frameStage c (frame_refl _ _) _) reg11
  rw [← c.index] at read
  have step := retire_compressed executeSite 0x6194 (.C_LD (0, cr 3, cr 5))
    c.p.pc (c.p.pc + 2) c.pc fetched (decode0 _ (zca_of_frame (frame_refl c.footprint _) c.misa))
    (after := put staged .x13 c.p.index)
    (execute_index _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  exact step

theorem step2 (c : Context) :
    (retireFetched executeSite).run (call1 c.p) = .ok true (call2 c.p) := by
  have pc : (call1 c.p).regs.get? .PC = some (c.p.pc + 2) := by
    simp [call1, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call1 c.p) = .ok (.F_RVC 0x6118) (call1 c.p) := by
    rw [fetch_at c 2 (by decide) (frame1 c) pc]
    rfl
  let staged := put (call1 c.p) .nextPC ((c.p.pc + 2) + 2)
  have reg10 : staged.regs.get? .x10 = some c.p.tablePtr := by
    simp [staged, call1, advance, put, Std.ExtDHashMap.get?_insert, c.tableReg]
  have read := table_word c (frameStage c (frame1 c) _) reg10
  rw [← c.table] at read
  have step := retire_compressed executeSite 0x6118 (.C_LD (0, cr 2, cr 6))
    (c.p.pc + 2) ((c.p.pc + 2) + 2) pc fetched (decode2 _ (zca_of_frame (frame1 c) c.misa))
    (after := put staged .x14 c.p.table)
    (execute_table _ _ read) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  have next : (c.p.pc + 2) + 2 = c.p.pc + 4 := by bv_omega
  simpa only [staged, call2, advance, next] using step

theorem step3 (c : Context) :
    (retireFetched executeSite).run (call2 c.p) = .ok true (call3 c.p) := by
  have pc : (call2 c.p).regs.get? .PC = some (c.p.pc + 4) := by
    simp [call2, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call2 c.p) = .ok (.F_RVC 0x8e99) (call2 c.p) := by
    rw [fetch_at c 4 (by decide) (frame2 c) pc]
    rfl
  let staged := put (call2 c.p) .nextPC ((c.p.pc + 4) + 2)
  have reg13 : staged.regs.get? .x13 = some c.p.index := by
    simp [staged, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok c.p.index staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x13 _ reg13]
  have reg14 : staged.regs.get? .x14 = some c.p.table := by
    simp [staged, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read14 : (rX_bits (r 14)).run staged = .ok c.p.table staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x14 _ reg14]
  have exec : (executeSite (.C_SUB (cr 5, cr 6))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (delta c.p)) := by
    change (execute_RTYPE (r 14) (r 13) (r 13) .SUB).run staged = _
    simp only [execute_RTYPE, run_bind, run_pure, read13, read14]
    rfl
  have next : (c.p.pc + 4) + 2 = c.p.pc + 6 := by bv_omega
  have step := retire_compressed executeSite 0x8e99 (.C_SUB (cr 5, cr 6))
    (c.p.pc + 4) ((c.p.pc + 4) + 2) pc fetched
    (decode4 _ (zca_of_frame (frame2 c) c.misa)) exec
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call3, advance, next] using step

theorem step4 (c : Context) :
    (retireFetched executeSite).run (call3 c.p) = .ok true (call4 c.p) := by
  have pc : (call3 c.p).regs.get? .PC = some (c.p.pc + 6) := by
    simp [call3, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call3 c.p) = .ok (.F_Base 0x000ba7b7) (call3 c.p) := by
    rw [fetch_at c 6 (by decide) (frame3 c) pc]
    rfl
  let staged := put (call3 c.p) .nextPC ((c.p.pc + 6) + 4)
  have exec : (executeSite (.UTYPE (186, r 15, .LUI))).run staged =
      .ok (.Retire_Success ()) (put staged .x15 761856) := by
    rfl
  have next : (c.p.pc + 6) + 4 = c.p.pc + 10 := by bv_omega
  have step := retire_base executeSite 0x000ba7b7 (.UTYPE (186, r 15, .LUI))
    (c.p.pc + 6) ((c.p.pc + 6) + 4) pc fetched
    (decode6 _ (landing_disabled c (frame3 c))) exec
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call4, advance, next] using step

theorem step5 (c : Context) :
    (retireFetched executeSite).run (call4 c.p) = .ok true (call5 c.p) := by
  have pc : (call4 c.p).regs.get? .PC = some (c.p.pc + 10) := by
    simp [call4, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call4 c.p) = .ok (.F_Base 0x2e978793) (call4 c.p) := by
    rw [fetch_at c 10 (by decide) (frame4 c) pc]
    rfl
  let staged := put (call4 c.p) .nextPC ((c.p.pc + 10) + 4)
  have reg15 : staged.regs.get? .x15 = some 761856 := by
    simp [staged, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read15 : (rX_bits (r 15)).run staged = .ok 761856 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ reg15]
  have exec : (executeSite (.ITYPE (745, r 15, r 15, .ADDI))).run staged =
      .ok (.Retire_Success ()) (put staged .x15 762601) := by
    simp only [executeSite, execute_ITYPE, run_bind, run_pure, read15]
    rfl
  have next : (c.p.pc + 10) + 4 = c.p.pc + 14 := by bv_omega
  have step := retire_base executeSite 0x2e978793 (.ITYPE (745, r 15, r 15, .ADDI))
    (c.p.pc + 10) ((c.p.pc + 10) + 4) pc fetched
    (decode8 _ (landing_disabled c (frame4 c))) exec
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call5, advance, next] using step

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
    mult_to_bits_half .Signed .Signed v (762601 : Address) .Low = v * 762601 := by
  change ((BitVec.ofInt 129 (v.toInt * (762601 : Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem step6 (c : Context) :
    (retireFetched executeSite).run (call5 c.p) = .ok true (call6 c.p) := by
  have pc : (call5 c.p).regs.get? .PC = some (c.p.pc + 14) := by
    simp [call5, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call5 c.p) = .ok (.F_Base 0x02f686b3) (call5 c.p) := by
    rw [fetch_at c 14 (by decide) (frame5 c) pc]
    rfl
  let staged := put (call5 c.p) .nextPC ((c.p.pc + 14) + 4)
  have reg13 : staged.regs.get? .x13 = some (delta c.p) := by
    simp [staged, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have reg15 : staged.regs.get? .x15 = some 762601 := by
    simp [staged, call5, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok (delta c.p) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x13 _ reg13]
  have read15 : (rX_bits (r 15)).run staged = .ok 762601 staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x15 _ reg15]
  have mul_eq : mult_to_bits_half .Signed .Signed (delta c.p) 762601 .Low = (delta c.p) * 762601 := by
    exact lowMul (delta c.p)
  have exec : (executeSite (.MUL (r 15, r 13, r 13, mulOp))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 ((delta c.p) * 762601)) := by
    simp only [executeSite, execute_MUL, run_bind, read13, read15, mulOp,
      mul_op.signed_rs1, mul_op.signed_rs2, mul_op.result_part, run_pure]
    erw [mul_eq]
    rfl
  have misa : (call5 c.p).regs.get? .misa = some 0x800000000014112d#64 :=
    ((frame5 c).1 .misa (by simp [ScratchRegister])).symm.trans c.misa
  have next : (c.p.pc + 14) + 4 = c.p.pc + 18 := by bv_omega
  have step := retire_base executeSite 0x02f686b3 (.MUL (r 15, r 13, r 13, mulOp))
    (c.p.pc + 14) ((c.p.pc + 14) + 4) pc fetched
    (decode10 _ (landing_disabled c (frame5 c)) misa) exec
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call6, advance, next] using step

theorem step7 (c : Context) :
    (retireFetched executeSite).run (call6 c.p) = .ok true (call7 c.p) := by
  have pc : (call6 c.p).regs.get? .PC = some (c.p.pc + 18) := by
    simp [call6, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call6 c.p) = .ok (.F_RVC 0x82f1) (call6 c.p) := by
    rw [fetch_at c 18 (by decide) (frame6 c) pc]
    rfl
  let staged := put (call6 c.p) .nextPC ((c.p.pc + 18) + 2)
  have reg13 : staged.regs.get? .x13 = some (delta c.p * 762601) := by
    simp [staged, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert]
  have read13 : (rX_bits (r 13)).run staged = .ok (delta c.p * 762601) staged := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x13 _ reg13]
  have exec : (executeSite (.C_SRLI (28, cr 5))).run staged =
      .ok (.Retire_Success ()) (put staged .x13 (value c.p)) := by
    change (execute_SHIFTIOP 28 (r 13) (r 13) .SRLI).run staged = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, read13, value]
    rfl
  have next : (c.p.pc + 18) + 2 = c.p.pc + 20 := by bv_omega
  have step := retire_compressed executeSite 0x82f1 (.C_SRLI (28, cr 5))
    (c.p.pc + 18) ((c.p.pc + 18) + 2) pc fetched
    (decode14 _ (zca_of_frame (frame6 c) c.misa)) exec
    (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call7, advance, next] using step

theorem step8 (c : Context) :
    (retireFetched executeSite).run (call7 c.p) = .ok true (call8 c.p) := by
  have pc : (call7 c.p).regs.get? .PC = some (c.p.pc + 20) := by
    simp [call7, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call7 c.p) = .ok (.F_RVC 0xe214) (call7 c.p) := by
    rw [fetch_at c 20 (by decide) (frame7 c) pc]
    rfl
  let staged := put (call7 c.p) .nextPC ((c.p.pc + 20) + 2)
  have reg12 : staged.regs.get? .x12 = some (c.p.output) := by
    simp [staged, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have reg13 : staged.regs.get? .x13 = some (value c.p) := by
    simp [staged, call7, call6, call5, call4, call3, call2, call1, advance, put, Std.ExtDHashMap.get?_insert, c.outputReg]
  have lease := c.wordPlatform.transport c.p.entry staged _ _
    (frameStage c (frame7 c) ((c.p.pc + 20) + 2)) c.output
  have next : (c.p.pc + 20) + 2 = c.p.pc + 22 := by bv_omega
  have step := retire_compressed executeSite 0xe214 (.C_SD (0, cr 4, cr 5))
    (c.p.pc + 20) ((c.p.pc + 20) + 2) pc fetched (decode16 _ (zca_of_frame (frame7 c) c.misa))
    (after := patchWord staged c.p.physical (value c.p))
    (store64_mapped staged _ _ _ lease c.outputAligned reg12 reg13) (by simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call8, advance, next] using step

theorem step9 (c : Context) :
    (retireFetched executeSite).run (call8 c.p) = .ok true (call9 c.p) := by
  have pc : (call8 c.p).regs.get? .PC = some (c.p.pc + 22) := by
    simp [call8, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call8 c.p) = .ok (.F_RVC 0x4501) (call8 c.p) := by
    rw [fetch_at c 22 (by decide) (frame8 c) pc]
    rfl
  let staged := put (call8 c.p) .nextPC ((c.p.pc + 22) + 2)
  have next : (c.p.pc + 22) + 2 = c.p.pc + 24 := by bv_omega
  have step := retire_compressed executeSite 0x4501 (.C_LI (0, r 10))
    (c.p.pc + 22) ((c.p.pc + 22) + 2) pc fetched (decode18 _ (zca_of_frame (frame8 c) c.misa))
    (after := put staged .x10 (0))
    (by rfl) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call9, advance, next] using step

theorem step10 (c : Context) :
    (retireFetched executeSite).run (call9 c.p) = .ok true (call10 c.p) := by
  have pc : (call9 c.p).regs.get? .PC = some (c.p.pc + 24) := by
    simp [call9, advance, put, Std.ExtDHashMap.get?_insert]
  have fetched : (fetch ()).run (call9 c.p) = .ok (.F_RVC 0x8082) (call9 c.p) := by
    rw [fetch_at c 24 (by decide) (frame9 c) pc]
    rfl
  let staged := put (call9 c.p) .nextPC ((c.p.pc + 24) + 2)
  have frame : ProtectedFrame c.footprint c.p.entry staged :=
    frameStage c (frame9 c) ((c.p.pc + 24) + 2)
  have link : staged.regs.get? .x1 = some c.p.target :=
    (frame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have atNext : staged.regs.get? .nextPC = some ((c.p.pc + 24) + 2) := by
    simp [staged, put, Std.ExtDHashMap.get?_insert]
  have next : (c.p.pc + 24) + 2 = c.p.pc + 26 := by bv_omega
  have step := retire_compressed executeSite 0x8082 (.C_JR (r 1))
    (c.p.pc + 24) (c.p.target) pc fetched (decode20 _ (zca_of_frame (frame9 c) c.misa))
    (after := put staged .nextPC c.p.target)
    (run_link_return staged _ _ link atNext c.targetAligned (zca_of_frame frame c.misa) (landing_disabled c frame)) (by simp [staged, put, Std.ExtDHashMap.get?_insert])
  simpa only [staged, call10, advance, next] using step

private theorem retirement_prefixes (c : Context) :
    (retireSteps 1).run c.p.entry = .ok true (call1 c.p) ∧
    (retireSteps 2).run c.p.entry = .ok true (call2 c.p) ∧
    (retireSteps 3).run c.p.entry = .ok true (call3 c.p) ∧
    (retireSteps 4).run c.p.entry = .ok true (call4 c.p) ∧
    (retireSteps 5).run c.p.entry = .ok true (call5 c.p) ∧
    (retireSteps 6).run c.p.entry = .ok true (call6 c.p) ∧
    (retireSteps 7).run c.p.entry = .ok true (call7 c.p) ∧
    (retireSteps 8).run c.p.entry = .ok true (call8 c.p) ∧
    (retireSteps 9).run c.p.entry = .ok true (call9 c.p) ∧
    (retireSteps 10).run c.p.entry = .ok true (call10 c.p) := by
  simp only [retireSteps, run_bind, step1 c, step2 c, step3 c, step4 c, step5 c,
    step6 c, step7 c, step8 c, step9 c, step10 c, run_pure, if_true, and_self]

theorem replayAt (load : Load .linuxRV) (s : State) (e : Entry load s) :
    let t := State.mk s.context (call10 s.context.p)
    registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  generalize hword : (registered.input s).word = outWord
  let c := s.context
  let t := State.mk c (call10 c.p)
  obtain ⟨one, two, three, four, five, six, seven, eight, nine, ten⟩ := retirement_prefixes c
  have mem : t.machine.mem = (patchWord s.machine c.p.physical outWord).mem := by
    have arithmetic_eq : value c.p = outWord := by
      rw [← hword]
      obtain ⟨layout, _⟩ := e.layout
      change value c.p = result (mappedBytes c.mapping c.p.tablePtr 8) (mappedBytes c.mapping c.p.indexPtr 8)
      rw [← c.index, ← c.table]
      exact arithmetic layout
    have eq : t.machine.mem = (patchWord c.p.entry c.p.physical (value c.p)).mem := by
      change (call10 c.p).mem = _
      rfl
    rw [eq, arithmetic_eq, e.initial]
  have zero : (retireSteps 0).run c.p.entry = .ok true c.p.entry := rfl
  have atEntry : c.p.pc = load.actualEntry := e.atEntry
  have seen : events s = trace .linuxRV (registered.publicKey load s) := by
    change events s = _
    unfold events
    rw [e.initial]
    simp only [show List.range 10 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] by decide, List.map_cons, List.map_nil]
    simp [observedReg, show s.context = c by rfl, zero, one, two, three, four, five, six, seven, eight, nine, c.pc, c.tableReg, c.indexReg, c.outputReg, call1, call2, call3, call4, call5, call6, call7, call8, call9,
      advance, put, Std.ExtDHashMap.get?_insert, patchWord, patchRAM,
      show List.range 8 = [0,1,2,3,4,5,6,7] by decide, Registered.trace, registered,
      atEntry, BitVec.add_zero]
  refine ⟨⟨rfl, ?_, seen.symm, by decide +kernel⟩, ?_, ?_, ?_⟩
  · rw [e.initial]
    exact ten
  · simp only [Machine.Output, hword]
    refine ⟨mem, ?_, ?_⟩
    · intro a outside
      change t.machine.mem[a]? = s.machine.mem[a]?
      rw [mem]
      exact patchWord_outside _ _ _ _ outside
    · intro i hi
      change t.machine.mem[(c.p.physical + BitVec.ofNat 64 i).toNat]? = _
      rw [mem]
      exact patchWord_byte _ _ _ _ hi
  · constructor
    · simp [registered, t, call10, call9, call8, call7, put, Std.ExtDHashMap.get?_insert, e.link]
    · intro reg atPC atNext at10 at13 at14 at15
      simp [registered, t, call10, call9, call8, call7, call6, call5, call4, call3, call2, call1, advance,
        patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
        put, Std.ExtDHashMap.get?_insert, Ne.symm atPC, Ne.symm atNext, Ne.symm at10, Ne.symm at13, Ne.symm at14, Ne.symm at15, e.initial] <;> rfl
  · simp [registered, t, call10, call9, call8, call7, call6, advance, put, Std.ExtDHashMap.get?_insert]

private theorem replay (load : Load .linuxRV) (s : State) (e : Entry load s) :
    ∃ t, registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 :=
  ⟨_, replayAt load s e⟩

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
    exact actual.2.2.1.trans proven.2.2.1.symm
  · intro load s e
    apply Registered.footprint_from_extents
    rw [show (registered.publicKey load s).entry = load.actualEntry from rfl, ← e.atEntry]
    exact s.context.codeExtent

end Quic.StreamIndex.RISCV64

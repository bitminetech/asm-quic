import Expected.QuicRefStreamRV
import Proofs.QuicRefStreamContract
import Proofs.QuicRefStreamRVReads
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.RefStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Equal)
open Quic.Put24.Contract Registered

private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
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

def siteInstruction : Nat → instruction
  | 0 => .C_LD (0, cr 3, cr 3)
  | 2 => .C_ADD (r 11, r 10)
  | 4 => .LOAD (4, r 11, r 5, true, 4)
  | 8 => .LOAD (936, r 10, r 6, false, 8)
  | 12 => .BTYPE (42, r 6, r 5, .BGEU)
  | 16 => .LOAD (928, r 10, r 6, false, 8)
  | 20 => .ITYPE (352, r 0, r 7, .ADDI)
  | 24 => .MUL (r 7, r 5, r 7, mulOp)
  | 28 => .C_ADD (r 6, r 7)
  | 30 => .RTYPE (r 6, r 10, r 7, .ADD)
  | 34 => .LOAD (4, r 7, r 5, true, 4)
  | 38 => .BTYPE (16, r 0, r 5, .BEQ)
  | 42 => .LOAD (0, r 7, r 5, true, 2)
  | 46 => .LOAD (2, r 11, r 7, true, 2)
  | 50 => .BTYPE (6, r 7, r 5, .BEQ)
  | 54 => .C_LI (0, r 6)
  | 56 => .STORE (0, r 6, r 12, 8)
  | 60 => .C_LI (0, r 10)
  | 62 => .C_JR (r 1)
  | _ => .C_LI (0, r 0)


private theorem fetch_at (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (c.p.pc + BitVec.ofNat 64 i)) :
    (fetch ()).run s = .ok (if isRVC (imageHalf i) then .F_RVC (imageHalf i)
      else .F_Base (imageWord i)) s := by
  obtain ⟨word, low, upper⟩ := c.codeScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.code i hi) c.misa pc (c.codeAligned i hi)

private theorem landing_disabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem decodeAt (c : Context) (s : RAMMachine) (i : Nat) (hi : i ∈ offsets)
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (if isRVC (imageHalf i) then encdec_compressed_backwards (imageHalf i)
      else encdec_backwards (imageWord i)).run s = .ok (siteInstruction i) s := by
  have compressed := zca_of_frame frame c.misa
  have landing := landing_disabled c frame
  have misa := (frame.1 .misa (by simp [ScratchRegister])).symm.trans c.misa
  obtain ⟨mul, zmmul⟩ := executableFeatures s misa
  simp only [offsets, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change EStateM.run (if isRVC _ then _ else _) s = _
    simp (config := {decide := true}) only [siteInstruction]
    first
    | (rw [if_pos (by decide)]; unfold encdec_compressed_backwards)
    | (rw [if_neg (by decide)]; unfold encdec_backwards)
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, compressed, landing, pause_enabled,
        mul, zmmul, decodeMul s 0 (Or.inl rfl), ↓reduceIte]
    first
    | rfl
    | rw [show Sail.BitVec.extractLsb (imageWord 24) 14 12 = 0#3 by decide]
      erw [decodeMul s 0 (Or.inl rfl)]
      dsimp only
      erw [mul]
      dsimp only
      erw [zmmul]
      rfl

private def addressAt (c : Context) (i : Nat) := c.p.pc + BitVec.ofNat 64 i

private def staged (s : RAMMachine) (c : Context) (off width : Nat) :=
  put s .nextPC (addressAt c off + BitVec.ofNat 64 width)

private def tick (s : RAMMachine) (target : Address) := put s .PC target

private theorem stageFrame (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (off width : Nat) :
    ProtectedFrame c.footprint c.p.entry (staged s c off width) :=
  frame_trans frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem fetchRetire (c : Context) {s after : RAMMachine} (off width : Nat)
    (site : off ∈ offsets) (widthAt : width = if isRVC (imageHalf off) then 2 else 4)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (addressAt c off))
    (next : Address) (atNext : after.regs.get? .nextPC = some next)
    (effect : (executeSite (siteInstruction off)).run (staged s c off width) =
      .ok (.Retire_Success ()) after) :
    (retireFetched executeSite).run s = .ok true (tick after next) := by
  have loaded := fetch_at c off site frame pc
  have decoded := decodeAt c s off site frame
  cases compressed : isRVC (imageHalf off)
  · simp only [compressed, Bool.false_eq_true, ↓reduceIte] at widthAt loaded decoded
    subst width
    exact retire_base executeSite (imageWord off) _ _ _ pc loaded decoded effect atNext
  · simp only [compressed, ↓reduceIte] at widthAt loaded decoded
    subst width
    exact retire_compressed executeSite (imageHalf off) _ _ _ pc loaded decoded effect atNext

private theorem accessRead (c : Context) {s : RAMMachine} (reg : regidx)
    (ptr off : Address) (width : Nat) (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits reg).run s = .ok ptr s)
    (permission : ReadLease c.mapping c.p.entry c.scope (ptr + off) width)
    (supported : width = 8 ∨ width = 4 ∨ width = 2) :
    (vmem_read reg off width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (ptr + off) width)) s := by
  obtain ⟨scope, grant, unmasked, aligned⟩ := permission
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 scope grant
  have unm := c.platform.transformLoad _ _ _ frame.1 unmasked
  have mode' := c.platform.userMode _ _ _ frame.1 entryMode
  rcases supported with rfl | rfl | rfl
  · exact registerWordRead reg source unm status mode atStatus' mprv user mode' ram aligned
  · exact registerWidth4Read reg source unm status mode atStatus' mprv user mode' ram aligned
  · exact registerWidth2Read reg source unm status mode atStatus' mprv user mode' ram aligned

private theorem loadEffect (s : RAMMachine) (source dest : regidx) (offset : BitVec 12)
    (width : Nat) (unsigned : Bool) (value : BitVec (8*width))
    (reg : Register) (width64 : RegisterType reg = BitVec 64)
    (legal : width ≤ 8)
    (read : (vmem_read source (sign_extend (m := 64) offset) width (.Load .Data)
      false false false).run s = .ok (.Ok value) s)
    (write : (wX_bits dest (extend_value unsigned value)).run s =
      .ok () (put s reg (width64.symm ▸ extend_value unsigned value))) :
    (execute_LOAD offset source dest unsigned width).run s =
      .ok (.Retire_Success ()) (put s reg (width64.symm ▸ extend_value unsigned value)) := by
  have allowed : ((PreSail.assert (width ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := by
    change ((PreSail.assert (width ≤b 8) _) : SailM Unit).run s = _
    have yes : (width ≤b 8) = true := by
      change decide (width ≤ 8) = true
      exact decide_eq_true legal
    rw [yes]
    rfl
  simp only [execute_LOAD, run_bind, allowed]
  erw [read]
  change (wX_bits dest (extend_value unsigned value) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [run_bind, write]
  rfl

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
    mult_to_bits_half .Signed .Signed v (352 : Address) .Low = v * 352 := by
  change ((BitVec.ofInt 129 (v.toInt * (352 : Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem branchGE (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BGEU).run s = .ok (.Retire_Success ())
      (if lhs.toNat < rhs.toNat then s else put s .nextPC target) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zKzJ_u lhs rhs = decide (¬ lhs.toNat < rhs.toNat) := by
    simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
    change decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = _
    apply Bool.eq_iff_iff.mpr
    simp <;> omega
  by_cases lt : lhs.toNat < rhs.toNat <;>
    simp [execute_BTYPE, run_bind, left, right, cmd, lt, run_pure, run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]


private def advance (s : RAMMachine) (c : Context) (off width : Nat)
    (reg : Register) (value : RegisterType reg) :=
  tick (put (staged s c off width) reg value) (addressAt c (off + width))

private theorem advanceFrame (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (off width : Nat)
    (reg : Register) (v : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame c.footprint c.p.entry (advance s c off width reg v) :=
  frame_trans (stageFrame c frame off width)
    (frame_trans (frame_put _ _ _ _ scratch) (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem stepAdvance (c : Context) (s : RAMMachine) (off width : Nat)
    (site : off ∈ offsets) (widthAt : width = if isRVC (imageHalf off) then 2 else 4)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (addressAt c off))
    (reg : Register) (v : RegisterType reg) (distinct : reg ≠ .nextPC)
    (effect : (executeSite (siteInstruction off)).run (staged s c off width) =
      .ok (.Retire_Success ()) (put (staged s c off width) reg v)) :
    (retireFetched executeSite).run s = .ok true (advance s c off width reg v) := by
  apply fetchRetire c off width site widthAt frame pc _ _ effect
  simp [staged, put, Std.ExtDHashMap.get?_insert, distinct, addressAt, BitVec.ofNat_add,
    BitVec.add_assoc]

private def refAddr (c : Context) := c.p.state + c.input.refOffset
private def slotAddr (c : Context) := c.p.state + c.input.slotOffset

private def state2 (c : Context) := advance c.p.entry c 0 2 .x11 (c.input.refOffset)
private theorem frame2 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state2 c) :=
  advanceFrame c (frame_refl _ _) _ _ _ _ (by simp [ScratchRegister])

private def state4 (c : Context) := advance (state2 c) c 2 2 .x11 (refAddr c)
private theorem frame4 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state4 c) :=
  advanceFrame c (frame2 c) _ _ _ _ (by simp [ScratchRegister])

private def state8 (c : Context) := advance (state4 c) c 4 4 .x5 (c.input.index.setWidth 64)
private theorem frame8 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state8 c) :=
  advanceFrame c (frame4 c) _ _ _ _ (by simp [ScratchRegister])

private def state12 (c : Context) := advance (state8 c) c 8 4 .x6 (c.input.count)
private def state16 (c : Context) := tick (staged (state12 c) c 12 4) (addressAt c 16)
private theorem frame12 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state12 c) :=
  advanceFrame c (frame8 c) _ _ _ _ (by simp [ScratchRegister])
private theorem frame16 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state16 c) :=
  frame_trans (stageFrame c (frame12 c) _ _) (frame_put _ _ _ _ (by simp [ScratchRegister]))

private def state20 (c : Context) := advance (state16 c) c 16 4 .x6 (c.input.table)
private theorem frame20 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state20 c) :=
  advanceFrame c (frame16 c) _ _ _ _ (by simp [ScratchRegister])

private def state24 (c : Context) := advance (state20 c) c 20 4 .x7 (352)
private theorem frame24 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state24 c) :=
  advanceFrame c (frame20 c) _ _ _ _ (by simp [ScratchRegister])

private def state28 (c : Context) := advance (state24 c) c 24 4 .x7 (c.input.index.setWidth 64 * 352)
private theorem frame28 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state28 c) :=
  advanceFrame c (frame24 c) _ _ _ _ (by simp [ScratchRegister])

private def state30 (c : Context) := advance (state28 c) c 28 2 .x6 (c.input.slotOffset)
private theorem frame30 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state30 c) :=
  advanceFrame c (frame28 c) _ _ _ _ (by simp [ScratchRegister])

private def state34 (c : Context) := advance (state30 c) c 30 4 .x7 (slotAddr c)
private theorem frame34 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state34 c) :=
  advanceFrame c (frame30 c) _ _ _ _ (by simp [ScratchRegister])

private def state38 (c : Context) := advance (state34 c) c 34 4 .x5 (c.input.used.setWidth 64)
private def state42 (c : Context) := tick (staged (state38 c) c 38 4) (addressAt c 42)
private theorem frame38 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state38 c) :=
  advanceFrame c (frame34 c) _ _ _ _ (by simp [ScratchRegister])
private theorem frame42 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state42 c) :=
  frame_trans (stageFrame c (frame38 c) _ _) (frame_put _ _ _ _ (by simp [ScratchRegister]))

private def state46 (c : Context) := advance (state42 c) c 42 4 .x5 (c.input.generation.setWidth 64)
private theorem frame46 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state46 c) :=
  advanceFrame c (frame42 c) _ _ _ _ (by simp [ScratchRegister])

private def state50 (c : Context) := advance (state46 c) c 46 4 .x7 (c.input.refGeneration.setWidth 64)
private theorem frame50 (c : Context) :
    ProtectedFrame c.footprint c.p.entry (state50 c) :=
  advanceFrame c (frame46 c) _ _ _ _ (by simp [ScratchRegister])


private theorem read5 (s : RAMMachine) (v : Address) (h : s.regs.get? .x5 = some v) :
    (rX_bits (r 5)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 _ h]

private theorem read6 (s : RAMMachine) (v : Address) (h : s.regs.get? .x6 = some v) :
    (rX_bits (r 6)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 _ h]

private theorem read7 (s : RAMMachine) (v : Address) (h : s.regs.get? .x7 = some v) :
    (rX_bits (r 7)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 _ h]

private theorem read10 (s : RAMMachine) (v : Address) (h : s.regs.get? .x10 = some v) :
    (rX_bits (r 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ h]

private theorem read11 (s : RAMMachine) (v : Address) (h : s.regs.get? .x11 = some v) :
    (rX_bits (r 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ h]

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem step0 (c : Context)  :
    (retireFetched executeSite).run c.p.entry = .ok true (state2 c) := by
  unfold state2
  apply stepAdvance c c.p.entry 0 2 (by decide) (by decide) (frame_refl _ _)
    (by simp [staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg, c.pc, addressAt]) _ _ (by decide)
  let t := staged c.p.entry c 0 2
  have reg : t.regs.get? .x11 = some (c.p.refWord) := by
    simp [t, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]
  have permit : ReadLease c.mapping c.p.entry c.scope ((c.p.refWord) + 0) 8 := by
    simpa [refAddr, slotAddr] using c.refLoad
  have accessed := accessRead c (r 11) (c.p.refWord) 0 8
    (stageFrame c (frame_refl _ _) 0 2) (read11 t _ reg) permit (by decide)
  have read : (vmem_read (r 11) (sign_extend (m := 64) (0 : BitVec 12)) 8
      (.Load .Data) false false false).run t = .ok (.Ok (c.input.refOffset)) t := by
    simpa [Context.input, inputFrom, refAddr, slotAddr] using accessed
  simpa only [signed_word] using loadEffect t (r 11) (r 11) 0 8 false (c.input.refOffset) .x11 rfl (by decide) read (by rfl)

private theorem step4 (c : Context)  :
    (retireFetched executeSite).run (state4 c) = .ok true (state8 c) := by
  unfold state8
  apply stepAdvance c (state4 c) 4 4 (by decide) (by decide) (frame4 c)
    (by simp [state2, state4, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg, c.pc]) _ _ (by decide)
  let t := staged (state4 c) c 4 4
  have reg : t.regs.get? .x11 = some (refAddr c) := by
    simp [t, state2, state4, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]
  have permit : ReadLease c.mapping c.p.entry c.scope ((refAddr c) + 4) 4 := by
    simpa [refAddr, slotAddr] using c.indexLoad
  have accessed := accessRead c (r 11) (refAddr c) 4 4
    (stageFrame c (frame4 c) 4 4) (read11 t _ reg) permit (by decide)
  have read : (vmem_read (r 11) (sign_extend (m := 64) (4 : BitVec 12)) 4
      (.Load .Data) false false false).run t = .ok (.Ok (c.input.index)) t := by
    simpa [Context.input, inputFrom, refAddr, slotAddr] using accessed
  exact loadEffect t (r 11) (r 5) 4 4 true (c.input.index) .x5 rfl (by decide) read (by rfl)

private theorem step8 (c : Context)  :
    (retireFetched executeSite).run (state8 c) = .ok true (state12 c) := by
  unfold state12
  apply stepAdvance c (state8 c) 8 4 (by decide) (by decide) (frame8 c)
    (by simp [state2, state4, state8, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg, c.pc]) _ _ (by decide)
  let t := staged (state8 c) c 8 4
  have reg : t.regs.get? .x10 = some (c.p.state) := by
    simp [t, state2, state4, state8, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]
  have permit : ReadLease c.mapping c.p.entry c.scope ((c.p.state) + 936) 8 := by
    simpa [refAddr, slotAddr] using c.countLoad
  have accessed := accessRead c (r 10) (c.p.state) 936 8
    (stageFrame c (frame8 c) 8 4) (read10 t _ reg) permit (by decide)
  have read : (vmem_read (r 10) (sign_extend (m := 64) (936 : BitVec 12)) 8
      (.Load .Data) false false false).run t = .ok (.Ok (c.input.count)) t := by
    simpa [Context.input, inputFrom, refAddr, slotAddr] using accessed
  simpa only [signed_word] using loadEffect t (r 10) (r 6) 936 8 false (c.input.count) .x6 rfl (by decide) read (by rfl)

private theorem step16 (c : Context) (inRange : c.input.index.toNat < c.input.count.toNat) :
    (retireFetched executeSite).run (state16 c) = .ok true (state20 c) := by
  unfold state20
  apply stepAdvance c (state16 c) 16 4 (by decide) (by decide) (frame16 c)
    (by simp [state2, state4, state8, state12, state16, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg, c.pc]) _ _ (by decide)
  let t := staged (state16 c) c 16 4
  have reg : t.regs.get? .x10 = some (c.p.state) := by
    simp [t, state2, state4, state8, state12, state16, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]
  have permit : ReadLease c.mapping c.p.entry c.scope ((c.p.state) + 928) 8 := by
    simpa [refAddr, slotAddr] using (c.tableLoad inRange)
  have accessed := accessRead c (r 10) (c.p.state) 928 8
    (stageFrame c (frame16 c) 16 4) (read10 t _ reg) permit (by decide)
  have read : (vmem_read (r 10) (sign_extend (m := 64) (928 : BitVec 12)) 8
      (.Load .Data) false false false).run t = .ok (.Ok (c.input.table)) t := by
    simpa [Context.input, inputFrom, refAddr, slotAddr] using accessed
  simpa only [signed_word] using loadEffect t (r 10) (r 6) 928 8 false (c.input.table) .x6 rfl (by decide) read (by rfl)

private theorem step34 (c : Context) (inRange : c.input.index.toNat < c.input.count.toNat) :
    (retireFetched executeSite).run (state34 c) = .ok true (state38 c) := by
  unfold state38
  apply stepAdvance c (state34 c) 34 4 (by decide) (by decide) (frame34 c)
    (by simp [state2, state4, state8, state12, state16, state20, state24, state28, state30, state34, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg, c.pc]) _ _ (by decide)
  let t := staged (state34 c) c 34 4
  have reg : t.regs.get? .x7 = some (slotAddr c) := by
    simp [t, state2, state4, state8, state12, state16, state20, state24, state28, state30, state34, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]
  have permit : ReadLease c.mapping c.p.entry c.scope ((slotAddr c) + 4) 4 := by
    simpa [refAddr, slotAddr] using (c.usedLoad inRange)
  have accessed := accessRead c (r 7) (slotAddr c) 4 4
    (stageFrame c (frame34 c) 34 4) (read7 t _ reg) permit (by decide)
  have read : (vmem_read (r 7) (sign_extend (m := 64) (4 : BitVec 12)) 4
      (.Load .Data) false false false).run t = .ok (.Ok (c.input.used)) t := by
    exact accessed
  exact loadEffect t (r 7) (r 5) 4 4 true (c.input.used) .x5 rfl (by decide) read (by rfl)

private theorem step42 (c : Context) (inRange : c.input.index.toNat < c.input.count.toNat) (used : c.input.used ≠ 0) :
    (retireFetched executeSite).run (state42 c) = .ok true (state46 c) := by
  unfold state46
  apply stepAdvance c (state42 c) 42 4 (by decide) (by decide) (frame42 c)
    (by simp [state2, state4, state8, state12, state16, state20, state24, state28, state30, state34, state38, state42, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg, c.pc]) _ _ (by decide)
  let t := staged (state42 c) c 42 4
  have reg : t.regs.get? .x7 = some (slotAddr c) := by
    simp [t, state2, state4, state8, state12, state16, state20, state24, state28, state30, state34, state38, state42, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]
  have permit : ReadLease c.mapping c.p.entry c.scope ((slotAddr c) + 0) 2 := by
    simpa [refAddr, slotAddr] using (c.genLoad inRange used)
  have accessed := accessRead c (r 7) (slotAddr c) 0 2
    (stageFrame c (frame42 c) 42 4) (read7 t _ reg) permit (by decide)
  have read : (vmem_read (r 7) (sign_extend (m := 64) (0 : BitVec 12)) 2
      (.Load .Data) false false false).run t = .ok (.Ok (c.input.generation)) t := by
    simpa [Context.input, inputFrom, slotAddr, Input.slotOffset] using accessed
  exact loadEffect t (r 7) (r 5) 0 2 true (c.input.generation) .x5 rfl (by decide) read (by rfl)

private theorem step46 (c : Context) (inRange : c.input.index.toNat < c.input.count.toNat) (used : c.input.used ≠ 0) :
    (retireFetched executeSite).run (state46 c) = .ok true (state50 c) := by
  unfold state50
  apply stepAdvance c (state46 c) 46 4 (by decide) (by decide) (frame46 c)
    (by simp [state2, state4, state8, state12, state16, state20, state24, state28, state30, state34, state38, state42, state46, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg, c.pc]) _ _ (by decide)
  let t := staged (state46 c) c 46 4
  have reg : t.regs.get? .x11 = some (refAddr c) := by
    simp [t, state2, state4, state8, state12, state16, state20, state24, state28, state30, state34, state38, state42, state46, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]
  have permit : ReadLease c.mapping c.p.entry c.scope ((refAddr c) + 2) 2 := by
    simpa [refAddr, slotAddr] using (c.refGenLoad inRange used)
  have accessed := accessRead c (r 11) (refAddr c) 2 2
    (stageFrame c (frame46 c) 46 4) (read11 t _ reg) permit (by decide)
  have read : (vmem_read (r 11) (sign_extend (m := 64) (2 : BitVec 12)) 2
      (.Load .Data) false false false).run t = .ok (.Ok (c.input.refGeneration)) t := by
    exact accessed
  exact loadEffect t (r 11) (r 7) 2 2 true (c.input.refGeneration) .x7 rfl (by decide) read (by rfl)

private theorem step2 (c : Context) :
    (retireFetched executeSite).run (state2 c) = .ok true (state4 c) := by
  unfold state4
  apply stepAdvance c (state2 c) 2 2 (by decide) (by decide) (frame2 c)
    (by simp [state2, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]) _ _ (by decide)
  let t := staged (state2 c) c 2 2
  have lhs := read11 t (c.input.refOffset) (by simp [t, state2, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg])
  have rhs := read10 t (c.p.state) (by simp [t, state2, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg])
  change (execute_RTYPE (r 10) (r 11) (r 11) .ADD).run t =
    .ok (.Retire_Success ()) (put t .x11 (refAddr c))
  simp only [execute_RTYPE, run_bind, run_pure, lhs, rhs]
  simp only [refAddr, BitVec.add_comm]
  rfl

private theorem step20 (c : Context) :
    (retireFetched executeSite).run (state20 c) = .ok true (state24 c) := by
  unfold state24
  apply stepAdvance c (state20 c) 20 4 (by decide) (by decide) (frame20 c)
    (by simp [state2, state4, state8, state12, state16, state20, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]) _ _ (by decide)
  rfl

private theorem step24 (c : Context) :
    (retireFetched executeSite).run (state24 c) = .ok true (state28 c) := by
  unfold state28
  apply stepAdvance c (state24 c) 24 4 (by decide) (by decide) (frame24 c)
    (by simp [state2, state4, state8, state12, state16, state20, state24, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]) _ _ (by decide)
  let t := staged (state24 c) c 24 4
  have lhs := read5 t (c.input.index.setWidth 64) (by simp [t, state2, state4, state8, state12, state16, state20, state24, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg])
  have rhs := read7 t (352) (by simp [t, state2, state4, state8, state12, state16, state20, state24, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg])
  change (execute_MUL (r 7) (r 5) (r 7) mulOp).run t =
    .ok (.Retire_Success ()) (put t .x7 (c.input.index.setWidth 64 * 352))
  simp only [execute_MUL, run_bind, run_pure, lhs, rhs, mulOp, mul_op.signed_rs1, mul_op.signed_rs2, mul_op.result_part]
  erw [lowMul]
  rfl

private theorem step28 (c : Context) :
    (retireFetched executeSite).run (state28 c) = .ok true (state30 c) := by
  unfold state30
  apply stepAdvance c (state28 c) 28 2 (by decide) (by decide) (frame28 c)
    (by simp [state2, state4, state8, state12, state16, state20, state24, state28, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]) _ _ (by decide)
  let t := staged (state28 c) c 28 2
  have lhs := read6 t (c.input.table) (by simp [t, state2, state4, state8, state12, state16, state20, state24, state28, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg])
  have rhs := read7 t (c.input.index.setWidth 64 * 352) (by simp [t, state2, state4, state8, state12, state16, state20, state24, state28, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg])
  change (execute_RTYPE (r 7) (r 6) (r 6) .ADD).run t =
    .ok (.Retire_Success ()) (put t .x6 (c.input.slotOffset))
  simp only [execute_RTYPE, run_bind, run_pure, lhs, rhs]
  rw [show c.input.table + c.input.index.setWidth 64 * 352 = c.input.slotOffset by
    exact (Quic.RefStream.selected_arithmetic _ _).symm]
  rfl

private theorem step30 (c : Context) :
    (retireFetched executeSite).run (state30 c) = .ok true (state34 c) := by
  unfold state34
  apply stepAdvance c (state30 c) 30 4 (by decide) (by decide) (frame30 c)
    (by simp [state2, state4, state8, state12, state16, state20, state24, state28, state30, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg]) _ _ (by decide)
  let t := staged (state30 c) c 30 4
  have lhs := read10 t (c.p.state) (by simp [t, state2, state4, state8, state12, state16, state20, state24, state28, state30, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg])
  have rhs := read6 t (c.input.slotOffset) (by simp [t, state2, state4, state8, state12, state16, state20, state24, state28, state30, staged, advance, tick, put, Std.ExtDHashMap.get?_insert, c.refReg, c.stateReg])
  change (execute_RTYPE (r 6) (r 10) (r 7) .ADD).run t =
    .ok (.Retire_Success ()) (put t .x7 (slotAddr c))
  simp only [execute_RTYPE, run_bind, run_pure, lhs, rhs]
  rfl


private theorem branchEQ (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BEQ).run s = .ok (.Retire_Success ())
      (if lhs = rhs then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  by_cases eq : lhs = rhs <;>
    simp [execute_BTYPE, run_bind, left, right, eq, run_pure,
      run_read s .PC pc atPC, dest, jump, RETIRE_SUCCESS]

private def branchState (c : Context) (s : RAMMachine) (off target : Nat) (take : Bool) :=
  let t := staged s c off 4
  tick (if take then put t .nextPC (addressAt c target) else t)
    (addressAt c (if take then target else off+4))

private theorem branchFrame (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) (off target : Nat) (take : Bool) :
    ProtectedFrame c.footprint c.p.entry (branchState c s off target take) := by
  unfold branchState tick
  apply frame_trans _ (frame_put _ _ _ _ (by simp [ScratchRegister]))
  cases take
  · exact stageFrame c frame off 4
  · exact frame_trans (stageFrame c frame off 4) (frame_put _ _ _ _ (by simp [ScratchRegister]))

private theorem stepBranch (c : Context) (s : RAMMachine) (off target : Nat) (take : Bool)
    (site : off ∈ offsets) (widthAt : 4 = if isRVC (imageHalf off) then 2 else 4)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (addressAt c off))
    (effect : (executeSite (siteInstruction off)).run (staged s c off 4) =
      .ok (.Retire_Success ())
        (if take then put (staged s c off 4) .nextPC (addressAt c target) else staged s c off 4)) :
    (retireFetched executeSite).run s = .ok true (branchState c s off target take) := by
  apply fetchRetire c off 4 site widthAt frame pc _ _ effect
  cases take <;> simp [staged, put, Std.ExtDHashMap.get?_insert, addressAt, BitVec.ofNat_add, BitVec.add_assoc]

private theorem step12 (c : Context) :
    (retireFetched executeSite).run (state12 c) = .ok true
      (branchState c (state12 c) 12 54 (decide (¬ c.input.index.toNat < c.input.count.toNat))) := by
  apply stepBranch c _ 12 54 _ (by decide) (by decide) (frame12 c)
    (by simp [state12, advance, tick, put, Std.ExtDHashMap.get?_insert])
  let t := staged (state12 c) c 12 4
  have lhs := read5 t (c.input.index.setWidth 64) (by
    simp [t, staged, state12, state8, advance, tick, put, Std.ExtDHashMap.get?_insert])
  have rhs := read6 t c.input.count (by
    simp [t, staged, state12, advance, tick, put, Std.ExtDHashMap.get?_insert])
  have pc : t.regs.get? .PC = some (addressAt c 12) := by
    simp [t, staged, state12, advance, tick, put, Std.ExtDHashMap.get?_insert]
  have eq := branchGE t (addressAt c 12) (addressAt c 54) _ _ 42 (r 5) (r 6)
    pc lhs rhs (by change c.p.pc + 12 + 42 = c.p.pc + 54; bv_omega)
    (c.codeAligned 54 (by decide)) (zca_of_frame (stageFrame c (frame12 c) 12 4) c.misa)
  have nat : (c.input.index.setWidth 64).toNat = c.input.index.toNat := by
    exact BitVec.toNat_setWidth_of_le (by decide)
  rw [nat] at eq
  by_cases h : c.input.index.toNat < c.input.count.toNat <;> simpa [executeSite, siteInstruction, h] using eq

private theorem step38 (c : Context) :
    (retireFetched executeSite).run (state38 c) = .ok true
      (branchState c (state38 c) 38 54 (decide (c.input.used = 0))) := by
  apply stepBranch c _ 38 54 _ (by decide) (by decide) (frame38 c)
    (by simp [state38, advance, tick, put, Std.ExtDHashMap.get?_insert])
  let t := staged (state38 c) c 38 4
  have lhs := read5 t (c.input.used.setWidth 64) (by
    simp [t, staged, state38, advance, tick, put, Std.ExtDHashMap.get?_insert])
  have pc : t.regs.get? .PC = some (addressAt c 38) := by
    simp [t, staged, state38, advance, tick, put, Std.ExtDHashMap.get?_insert]
  have eq := branchEQ t (addressAt c 38) (addressAt c 54) _ 0 16 (r 5) (r 0)
    pc lhs rfl (by change c.p.pc + 38 + 16 = c.p.pc + 54; bv_omega)
    (c.codeAligned 54 (by decide)) (zca_of_frame (stageFrame c (frame38 c) 38 4) c.misa)
  have z : c.input.used.setWidth 64 = 0 ↔ c.input.used = 0 := by
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := c.input.used)]
    simp only [BitVec.toNat_setWidth_of_le (show 32 ≤ 64 by decide),
      BitVec.toNat_setWidth_of_le (show 16 ≤ 64 by decide)]
    rfl
  simpa only [executeSite, siteInstruction, z, decide_eq_true_eq] using eq

private theorem step50 (c : Context) :
    (retireFetched executeSite).run (state50 c) = .ok true
      (branchState c (state50 c) 50 56 (decide (c.input.generation = c.input.refGeneration))) := by
  apply stepBranch c _ 50 56 _ (by decide) (by decide) (frame50 c)
    (by simp [state50, advance, tick, put, Std.ExtDHashMap.get?_insert])
  let t := staged (state50 c) c 50 4
  have lhs := read5 t (c.input.generation.setWidth 64) (by
    simp [t, staged, state50, state46, advance, tick, put, Std.ExtDHashMap.get?_insert])
  have rhs := read7 t (c.input.refGeneration.setWidth 64) (by
    simp [t, staged, state50, advance, tick, put, Std.ExtDHashMap.get?_insert])
  have pc : t.regs.get? .PC = some (addressAt c 50) := by
    simp [t, staged, state50, advance, tick, put, Std.ExtDHashMap.get?_insert]
  have eq := branchEQ t (addressAt c 50) (addressAt c 56) _ _ 6 (r 5) (r 7)
    pc lhs rhs (by change c.p.pc + 50 + 6 = c.p.pc + 56; bv_omega)
    (c.codeAligned 56 (by decide)) (zca_of_frame (stageFrame c (frame50 c) 50 4) c.misa)
  have z : c.input.generation.setWidth 64 = c.input.refGeneration.setWidth 64 ↔
      c.input.generation = c.input.refGeneration := by
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := c.input.generation)]
    simp only [BitVec.toNat_setWidth_of_le (show 32 ≤ 64 by decide),
      BitVec.toNat_setWidth_of_le (show 16 ≤ 64 by decide)]
  simpa only [executeSite, siteInstruction, z, decide_eq_true_eq] using eq


private def miss (c : Context) (s : RAMMachine) := advance s c 54 2 .x6 0
private def writeOut (c : Context) (s : RAMMachine) (value : Address) :=
  tick (patchWord (staged s c 56 4) c.p.physical value) (addressAt c 60)
private def zeroStatus (c : Context) (s : RAMMachine) := advance s c 60 2 .x10 0
private def finish (c : Context) (s : RAMMachine) :=
  tick (put (staged s c 62 2) .nextPC c.p.target) c.p.target

private theorem step54 (c : Context) (s : RAMMachine)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (addressAt c 54)) :
    (retireFetched executeSite).run s = .ok true (miss c s) :=
  stepAdvance c s 54 2 (by decide) (by decide) frame pc .x6 0 (by decide) rfl

private theorem writeFrame (c : Context) {s : RAMMachine} (value : Address)
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    ProtectedFrame c.footprint c.p.entry (writeOut c s value) :=
  frame_trans (stageFrame c frame 56 4)
    (frame_trans (frame_patchWord _ _ _ _ c.separate)
      (frame_put _ _ _ _ (by simp [ScratchRegister])))

private theorem step56 (c : Context) (s : RAMMachine) (value : Address)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (addressAt c 56))
    (source : s.regs.get? .x6 = some value)
    (output : s.regs.get? .x12 = some c.p.output) :
    (retireFetched executeSite).run s = .ok true (writeOut c s value) := by
  let t := staged s c 56 4
  have framed := stageFrame c frame 56 4
  have pointer : t.regs.get? .x12 = some c.p.output :=
    by simpa [t, staged, put, Std.ExtDHashMap.get?_insert] using output
  have data : t.regs.get? .x6 = some value := by
    simpa [t, staged, put, Std.ExtDHashMap.get?_insert] using source
  have ram := c.wordPlatform.transport c.p.entry t _ _ framed c.output
  apply fetchRetire c 56 4 (by decide) (by decide) frame pc _ _
    (store64_mapped t _ _ _ ram c.outputAligned pointer data)
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
    t, staged, put, Std.ExtDHashMap.get?_insert, addressAt, BitVec.add_assoc]

private theorem step60 (c : Context) (s : RAMMachine) (value : Address)
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (retireFetched executeSite).run (writeOut c s value) = .ok true
      (zeroStatus c (writeOut c s value)) :=
  stepAdvance c _ 60 2 (by decide) (by decide) (writeFrame c value frame)
    (by simp [writeOut, tick, put, Std.ExtDHashMap.get?_insert]) .x10 0 (by decide) rfl

private theorem step62 (c : Context) (s : RAMMachine) (value : Address)
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (retireFetched executeSite).run (zeroStatus c (writeOut c s value)) = .ok true
      (finish c (zeroStatus c (writeOut c s value))) := by
  let base := zeroStatus c (writeOut c s value)
  let t := staged base c 62 2
  have framed : ProtectedFrame c.footprint c.p.entry base :=
    advanceFrame c (writeFrame c value frame) _ _ _ _ (by simp [ScratchRegister])
  have stagedFrame := stageFrame c framed 62 2
  have link : t.regs.get? .x1 = some c.p.target :=
    (stagedFrame.1 .x1 (by simp [ScratchRegister])).symm.trans c.linkReg
  have next : t.regs.get? .nextPC = some (addressAt c 62 + 2) := by
    simp [t, staged, put, Std.ExtDHashMap.get?_insert]
  apply fetchRetire c 62 2 (by decide) (by decide) framed
    (by simp [base, zeroStatus, advance, tick, put, Std.ExtDHashMap.get?_insert]) _ _
    (run_link_return t _ _ link next c.targetAligned (zca_of_frame stagedFrame c.misa)
      (landing_disabled c stagedFrame))
  simp [t, put, Std.ExtDHashMap.get?_insert]


private def outState (c : Context) := branchState c (state12 c) 12 54 true
private def unusedState (c : Context) := branchState c (state38 c) 38 54 true
private def staleState (c : Context) := branchState c (state50 c) 50 56 false
private def liveState (c : Context) := branchState c (state50 c) 50 56 true

private def preWrite (c : Context) : Path → RAMMachine
  | .outOfTable => miss c (outState c)
  | .unused => miss c (unusedState c)
  | .stale => miss c (staleState c)
  | .live => liveState c

private def resultWord (c : Context) (p : Path) : Address :=
  if p = .live then c.input.slotOffset else 0

private def afterWrite (c : Context) (p : Path) := writeOut c (preWrite c p) (resultWord c p)
private def afterStatus (c : Context) (p : Path) := zeroStatus c (afterWrite c p)
private def finalState (c : Context) (p : Path) := finish c (afterStatus c p)

private theorem preWriteFrame (c : Context) (p : Path) :
    ProtectedFrame c.footprint c.p.entry (preWrite c p) := by
  cases p
  · exact advanceFrame c (branchFrame c (frame12 c) 12 54 true) _ _ _ _ (by simp [ScratchRegister])
  · exact advanceFrame c (branchFrame c (frame38 c) 38 54 true) _ _ _ _ (by simp [ScratchRegister])
  · exact advanceFrame c (branchFrame c (frame50 c) 50 56 false) _ _ _ _ (by simp [ScratchRegister])
  · exact branchFrame c (frame50 c) 50 56 true

private theorem nextWrite (c : Context) (p : Path) :
    (retireFetched executeSite).run (preWrite c p) = .ok true (afterWrite c p) := by
  apply step56 c _ _ (preWriteFrame c p)
  · cases p <;> simp [preWrite, miss, outState, unusedState, staleState, liveState,
      branchState, advance, tick, put, Std.ExtDHashMap.get?_insert]
  · cases p <;> simp [preWrite, resultWord, miss, liveState, branchState, state50, state46,
      state42, state38, state34, state30, advance, tick, staged, put, Std.ExtDHashMap.get?_insert]
  · cases p <;> simp [preWrite, miss, outState, unusedState, staleState, liveState,
      branchState, state50, state46, state42, state38, state34, state30, state28, state24,
      state20, state16, state12, state8, state4, state2, advance, tick, staged, put,
      Std.ExtDHashMap.get?_insert, c.outputReg]

private theorem nextStatus (c : Context) (p : Path) :
    (retireFetched executeSite).run (afterWrite c p) = .ok true (afterStatus c p) :=
  step60 c _ _ (preWriteFrame c p)

private theorem nextReturn (c : Context) (p : Path) :
    (retireFetched executeSite).run (afterStatus c p) = .ok true (finalState c p) :=
  step62 c _ _ (preWriteFrame c p)

private theorem missOut (c : Context) :
    (retireFetched executeSite).run (outState c) = .ok true (preWrite c .outOfTable) :=
  step54 c _ (branchFrame c (frame12 c) 12 54 true)
    (by simp [outState, branchState, tick, put, Std.ExtDHashMap.get?_insert])

private theorem missUnused (c : Context) :
    (retireFetched executeSite).run (unusedState c) = .ok true (preWrite c .unused) :=
  step54 c _ (branchFrame c (frame38 c) 38 54 true)
    (by simp [unusedState, branchState, tick, put, Std.ExtDHashMap.get?_insert])

private theorem missStale (c : Context) :
    (retireFetched executeSite).run (staleState c) = .ok true (preWrite c .stale) :=
  step54 c _ (branchFrame c (frame50 c) 50 56 false)
    (by simp [staleState, branchState, tick, put, Std.ExtDHashMap.get?_insert])


private theorem resultEq (c : Context) :
    resultWord c c.input.path = c.input.word := by
  symm
  simpa [Input.word, Input.path, Input.slotOffset, resultWord] using
    Quic.RefStream.result_of_path c.input.table c.input.count c.input.index c.input.refGeneration
      (fun _ => (c.input.used, c.input.generation.setWidth 32))

private theorem add_sub_offset (x y : Address) : x + y - x = y := by bv_omega

private theorem machineReplay (load : Load .linuxRV) (s : State) (e : Entry load s) :
    (retireSteps (steps s.context.input.path)).run s.machine =
      .ok true (finalState s.context s.context.input.path) ∧
    events s = trace .linuxRV (registered.publicKey load s) := by
  let c := s.context
  have eqC : s.context = c := rfl
  have atEntry : c.p.pc = load.actualEntry := e.atEntry
  change (retireSteps (steps c.input.path)).run s.machine = _ ∧ _
  unfold events
  rw [e.initial, eqC]
  by_cases bound : c.input.index.toNat < c.input.count.toNat
  · have jump12 : (retireFetched executeSite).run (state12 c) = .ok true (state16 c) := by
      simpa [bound, branchState, state16] using step12 c
    by_cases used : c.input.used = (0#32)
    · have jump38 : (retireFetched executeSite).run (state38 c) = .ok true (unusedState c) := by
        simpa [used, unusedState] using step38 c
      have path : c.input.path = .unused := by simp [Input.path, RefStream.path, bound, used]
      rw [path]
      constructor
      · simp only [steps, retireSteps, run_bind, run_pure, if_true, step0 c, step2 c, step4 c,
          step8 c, jump12, step16 c bound, step20 c, step24 c, step28 c, step30 c,
          step34 c bound, jump38, missUnused c, nextWrite c, nextStatus c, nextReturn c]
      · simp only [steps, show List.range 16 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] by decide,
          List.map_cons, List.map_nil, retireSteps, run_bind, run_pure, if_true,
          step0 c, step2 c, step4 c, step8 c, jump12, step16 c bound, step20 c, step24 c, step28 c, step30 c, step34 c bound, jump38, missUnused c, nextWrite c, nextStatus c]
        simp [observation, trace, registered, x86, eqC, path, refAddr, slotAddr,
          preWrite, afterStatus, afterWrite, writeOut, zeroStatus, miss, outState, unusedState,
          staleState, liveState, branchState, state50, state46, state42, state38, state34,
          state30, state28, state24, state20, state16, state12, state8, state4, state2, advance,
          staged, tick, put, patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
          Std.ExtDHashMap.get?_insert, c.pc, c.refReg, c.stateReg, c.outputReg, addressAt, atEntry, add_sub_offset]
    · have jump38 : (retireFetched executeSite).run (state38 c) = .ok true (state42 c) := by
        simpa [used, branchState, state42] using step38 c
      by_cases same : c.input.generation = c.input.refGeneration
      · have jump50 : (retireFetched executeSite).run (state50 c) = .ok true (preWrite c .live) := by
          simpa [same, preWrite, liveState] using step50 c
        have path : c.input.path = .live := by simp [Input.path, RefStream.path, bound, used, same]
        rw [path]
        constructor
        · simp only [steps, retireSteps, run_bind, run_pure, if_true, step0 c, step2 c, step4 c,
            step8 c, jump12, step16 c bound, step20 c, step24 c, step28 c, step30 c,
            step34 c bound, jump38, step42 c bound used, step46 c bound used, jump50,
            nextWrite c, nextStatus c, nextReturn c]
        · simp only [steps, show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] by decide,
            List.map_cons, List.map_nil, retireSteps, run_bind, run_pure, if_true,
            step0 c, step2 c, step4 c, step8 c, jump12, step16 c bound, step20 c, step24 c, step28 c, step30 c, step34 c bound, jump38, step42 c bound used, step46 c bound used, jump50, nextWrite c, nextStatus c]
          simp [observation, trace, registered, x86, eqC, path, refAddr, slotAddr,
            preWrite, afterStatus, afterWrite, writeOut, zeroStatus, miss, outState, unusedState,
            staleState, liveState, branchState, state50, state46, state42, state38, state34,
            state30, state28, state24, state20, state16, state12, state8, state4, state2, advance,
            staged, tick, put, patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
            Std.ExtDHashMap.get?_insert, c.pc, c.refReg, c.stateReg, c.outputReg, addressAt, atEntry, add_sub_offset]
      · have jump50 : (retireFetched executeSite).run (state50 c) = .ok true (staleState c) := by
          simpa [same, staleState] using step50 c
        have path : c.input.path = .stale := by simp [Input.path, RefStream.path, bound, used, same]
        rw [path]
        constructor
        · simp only [steps, retireSteps, run_bind, run_pure, if_true, step0 c, step2 c, step4 c,
            step8 c, jump12, step16 c bound, step20 c, step24 c, step28 c, step30 c,
            step34 c bound, jump38, step42 c bound used, step46 c bound used, jump50,
            missStale c, nextWrite c, nextStatus c, nextReturn c]
        · simp only [steps, show List.range 19 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] by decide,
            List.map_cons, List.map_nil, retireSteps, run_bind, run_pure, if_true,
            step0 c, step2 c, step4 c, step8 c, jump12, step16 c bound, step20 c, step24 c, step28 c, step30 c, step34 c bound, jump38, step42 c bound used, step46 c bound used, jump50, missStale c, nextWrite c, nextStatus c]
          simp [observation, trace, registered, x86, eqC, path, refAddr, slotAddr,
            preWrite, afterStatus, afterWrite, writeOut, zeroStatus, miss, outState, unusedState,
            staleState, liveState, branchState, state50, state46, state42, state38, state34,
            state30, state28, state24, state20, state16, state12, state8, state4, state2, advance,
            staged, tick, put, patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
            Std.ExtDHashMap.get?_insert, c.pc, c.refReg, c.stateReg, c.outputReg, addressAt, atEntry, add_sub_offset]
  · have jump12 : (retireFetched executeSite).run (state12 c) = .ok true (outState c) := by
      simpa [bound, outState] using step12 c
    have path : c.input.path = .outOfTable := by simp [Input.path, RefStream.path, bound]
    rw [path]
    constructor
    · simp only [steps, retireSteps, run_bind, run_pure, if_true, step0 c, step2 c, step4 c,
        step8 c, jump12, missOut c, nextWrite c, nextStatus c, nextReturn c]
    · simp only [steps, show List.range 9 = [0,1,2,3,4,5,6,7,8] by decide,
        List.map_cons, List.map_nil, retireSteps, run_bind, run_pure, if_true,
        step0 c, step2 c, step4 c, step8 c, jump12, missOut c, nextWrite c, nextStatus c]
      simp [observation, trace, registered, x86, eqC, path, refAddr, slotAddr,
        preWrite, afterStatus, afterWrite, writeOut, zeroStatus, miss, outState, unusedState,
        staleState, liveState, branchState, state50, state46, state42, state38, state34,
        state30, state28, state24, state20, state16, state12, state8, state4, state2, advance,
        staged, tick, put, patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide,
        Std.ExtDHashMap.get?_insert, c.pc, c.refReg, c.stateReg, c.outputReg, addressAt, atEntry, add_sub_offset]


private theorem replay (load : Load .linuxRV) (s : State) (e : Entry load s) :
    ∃ t, registered.fetched load s (trace .linuxRV (registered.publicKey load s)) t ∧
      registered.Output s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  let c := s.context
  let t := State.mk c (finalState c c.input.path)
  obtain ⟨run, seen⟩ := machineReplay load s e
  have mem : t.machine.mem = (patchWord s.machine c.p.physical (registered.input s).word).mem := by
    change (finalState c c.input.path).mem = (patchWord s.machine c.p.physical c.input.word).mem
    rw [e.initial, ← resultEq c]
    generalize c.input.path = p
    cases p <;> rfl
  refine ⟨t, ⟨rfl, run, seen.symm⟩, ?_, ?_, ?_⟩
  · refine ⟨mem, ?_, ?_⟩
    · intro a outside
      change t.machine.mem[a]? = s.machine.mem[a]?
      rw [mem]
      exact patchWord_outside _ _ _ _ outside
    · intro i hi
      change t.machine.mem[(c.p.physical + BitVec.ofNat 64 i).toNat]? = _
      rw [mem]
      exact patchWord_byte _ _ _ _ hi
  · constructor
    · simp [registered, t, finalState, finish, tick, put, Std.ExtDHashMap.get?_insert,
        show c.p.target = load.actualCall + 4 from e.link]
    · intro reg atPC atNext at5 at6 at7 at10 at11
      change (finalState c c.input.path).regs.get? reg = s.machine.regs.get? reg
      rw [e.initial]
      cases c.input.path <;>
        simp [finalState, finish, afterStatus, zeroStatus, afterWrite, writeOut, preWrite, miss,
          outState, unusedState, staleState, liveState, branchState, state50, state46,
          state42, state38, state34, state30, state28, state24, state20, state16, state12,
          state8, state4, state2, advance, tick, staged, patchWord, patchRAM,
          show List.range 8 = [0,1,2,3,4,5,6,7] by decide, put, Std.ExtDHashMap.get?_insert,
          Ne.symm atPC, Ne.symm atNext, Ne.symm at5, Ne.symm at6, Ne.symm at7, Ne.symm at10, Ne.symm at11] <;> rfl
  · simp [registered, t, finalState, finish, afterStatus, zeroStatus, advance, tick, staged,
      put, Std.ExtDHashMap.get?_insert]

private theorem fetchBounded (entry pc : Address) (valid : (Quic.Baseline.Region.mk entry 66).Valid)
    (event : Event) (membership : event ∈ fetchEventsAt .linuxRV entry pc) :
    Fits ⟨entry, 66⟩ event := by
  let off := (pc - entry).toNat
  have address : pc = entry + BitVec.ofNat 64 off := by
    unfold off
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have bounds : ∀ pair ∈ fetchSites .linuxRV, pair.1 + pair.2 ≤ 66 ∧ 0 < pair.2 := by
    decide +kernel
  change event ∈ (if .linuxRV = Profile.linuxRV ∧ off ∈ [30,34,38,42,46,50] then _
    else _) at membership
  simp only [true_and] at membership
  by_cases special : off ∈ [30,34,38,42,46,50]
  · have hi : off + 4 ≤ 66 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at special
      rcases special with h | h | h | h | h | h <;> rw [h] <;> decide
    simp only [show Profile.linuxRV = Profile.linuxRV ∧ off ∈ [30,34,38,42,46,50] from ⟨rfl, special⟩,
      ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl
    · rw [address]
      exact offset_fits entry 66 off 2 valid (by omega) (by decide)
    · have next : pc + 2 = entry + BitVec.ofNat 64 (off + 2) := by
        rw [address, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      rw [next]
      exact offset_fits entry 66 (off + 2) 2 valid (by omega) (by decide)
  · rw [if_neg special] at membership
    obtain ⟨⟨i, width⟩, h, rfl⟩ := List.mem_map.mp membership
    obtain ⟨listed, hit⟩ := List.mem_filter.mp h
    have hi : i = off := by simpa using hit
    obtain ⟨small, pos⟩ := bounds (i,width) listed
    rw [address, ← hi]
    exact offset_fits entry 66 i width valid small pos
private theorem dataBounded (k : Registered.Public) (n : Nat) (e : Event)
    (refIndex : Fits ⟨k.state, n⟩ ⟨.read, k.state + k.refOffset + 4, 4⟩)
    (refGen : Fits ⟨k.state, n⟩ ⟨.read, k.state + k.refOffset + 2, 2⟩)
    (ct : Fits ⟨k.state, n⟩ ⟨.read, k.state + 936, 8⟩)
    (tb : Fits ⟨k.state, n⟩ ⟨.read, k.state + 928, 8⟩)
    (used : k.path ≠ .outOfTable → Fits ⟨k.state, n⟩ ⟨.read, k.state + k.slotOffset + 4, 4⟩)
    (gen : k.path ≠ .outOfTable → Fits ⟨k.state, n⟩ ⟨.read, k.state + k.slotOffset, 2⟩)
    (step : Registered.TraceEvent) (seen : step ∈ trace .linuxRV k)
    (access : e ∈ datums step) :
    match e.kind with
    | .read => Fits ⟨k.refWord, 8⟩ e ∨ Fits ⟨k.state, n⟩ e ∨ Fits ⟨k.stack, (Profile.linuxRV).stack⟩ e
    | .write => Fits ⟨k.output, 8⟩ e
    | .fetch => False := by
  have out : Fits ⟨k.output, 8⟩ ⟨.write, k.output, 8⟩ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ref : Fits ⟨k.refWord, 8⟩ ⟨.read, k.refWord, 8⟩ := ⟨Nat.le_refl _, Nat.le_refl _⟩
  cases h : k.path <;>
    simp [trace, x86, h, List.mem_cons] at seen <;>
    simp [h] at used gen <;>
    (iterate 22
      all_goals
        first
        | subst step
        | (rcases seen with rfl | seen)
        | skip) <;>
    simp [datums] at access <;> subst e <;>
    first
    | exact out
    | exact Or.inl ref
    | exact Or.inr (Or.inl refIndex)
    | exact Or.inr (Or.inl refGen)
    | exact Or.inr (Or.inl ct)
    | exact Or.inr (Or.inl tb)
    | exact Or.inr (Or.inl used)
    | exact Or.inr (Or.inl gen)

private theorem bounded (load : Load .linuxRV) (s : State) (e : Entry load s) :
    Registered.Footprint .linuxRV (registered.publicKey load s) (s.context.p.stateSize) := by
  obtain ⟨layout, size⟩ := e.layout
  let k := registered.publicKey load s
  have valid : (Quic.Baseline.Region.mk k.state (s.context.p.stateSize)).Valid := by
    change s.context.p.state.toNat + s.context.p.stateSize ≤ 2 ^ 64
    exact size ▸ layout.stateExtent
  have header : 944 ≤ s.context.p.stateSize := size ▸ table_header_fits layout
  have refFits (off wid : Nat) (inside : off + wid ≤ 16) (pos : 0 < wid) :
      Fits ⟨k.state, s.context.p.stateSize⟩ ⟨.read, k.state + k.refOffset + BitVec.ofNat 64 off, wid⟩ := by
    have extent : k.refOffset.toNat + 16 ≤ s.context.p.stateSize := size ▸ layout.refInState
    rw [BitVec.add_assoc, ← (show BitVec.ofNat 64 k.refOffset.toNat = k.refOffset from BitVec.ofNat_toNat ..), ← BitVec.ofNat_add]
    exact offset_fits k.state (s.context.p.stateSize) (k.refOffset.toNat + off) wid valid (by omega) pos
  have slotFits (pathValid : k.path ≠ .outOfTable) (off wid : Nat) (inside : off + wid ≤ 352) (pos : 0 < wid) :
      Fits ⟨k.state, s.context.p.stateSize⟩ ⟨.read, k.state + k.slotOffset + BitVec.ofNat 64 off, wid⟩ := by
    have validIndex : s.context.input.index.toNat < s.context.input.count.toNat := by
      by_cases present : s.context.input.index.toNat < s.context.input.count.toNat
      · exact present
      · exfalso
        apply pathValid
        change s.context.input.path = .outOfTable
        unfold Input.path path
        change (if s.context.input.index.toNat < s.context.input.count.toNat then _ else _) = _
        simp [present]
    have extent : k.slotOffset.toNat + 352 ≤ s.context.p.stateSize :=
      size ▸ (selected_fits layout s.context.input.index validIndex).2.1
    rw [BitVec.add_assoc, ← (show BitVec.ofNat 64 k.slotOffset.toNat = k.slotOffset from BitVec.ofNat_toNat ..), ← BitVec.ofNat_add]
    exact offset_fits k.state (s.context.p.stateSize) (k.slotOffset.toNat + off) wid valid (by omega) pos
  intro step mem
  constructor
  · intro event membership
    have extent : codeExtent .linuxRV = 66 := by rfl
    rw [extent]
    exact fetchBounded k.entry step.1 (by simpa [k, registered, ← e.atEntry] using s.context.codeExtent) event membership
  · intro event access
    exact dataBounded k _ event (refFits 4 4 (by decide) (by decide))
      (refFits 2 2 (by decide) (by decide))
      (offset_fits k.state (s.context.p.stateSize) 936 8 valid header (by decide))
      (offset_fits k.state (s.context.p.stateSize) 928 8 valid (by omega) (by decide))
      (fun h => slotFits h 4 4 (by decide) (by decide))
      (fun h => by simpa using slotFits h 0 2 (by decide) (by decide)) step mem access


theorem linux_equal : LinuxExpected := by
  apply equal_from_fetched registered replay
  · intro load s left right a b ha hb
    have context := ha.1.trans hb.1.symm
    have machine := (EStateM.Result.ok.inj (ha.2.1.symm.trans hb.2.1)).2
    exact ⟨by cases a; cases b; cases context; cases machine; rfl, ha.2.2.trans hb.2.2.symm⟩
  · exact bounded

end Quic.RefStream.RISCV64

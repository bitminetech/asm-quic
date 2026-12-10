import Expected.QuicPTOPeriodRISCV64Remaining
import Proofs.QuicPTOPeriodReference
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.PTOPeriod.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev cr : BitVec 3 → cregidx := .Cregidx

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

set_option linter.unusedSimpArgs false

private theorem decodeRegister (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pauseEnabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem decode0 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x618c).run s = .ok (.C_LD (0, cr 3, cr 3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4689).run s = .ok (.C_LI (2, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode96 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4509).run s = .ok (.C_LI (2, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode98 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x04b6ee63).run s = .ok (.BTYPE (92, r 11, r 13, .BLTU)) s := by
  have branch : (encdec_bop_backwards (Sail.BitVec.extractLsb (0x04b6ee63#32) 14 12)).run s =
      .ok .BLTU s := by rfl
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, branch, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem fetchAt (c : FullContext) {s : RAMMachine} (i : Nat) (hi : i ∈ allOffsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base i)) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base (highHalf c.map c.p.base i ++ halfword i)) s := by
  obtain ⟨word, low, upper⟩ := c.allScope i hi
  exact fetch_from_initial_frame c.platform frame _ _ _ word low upper
    (c.allCode i hi) c.misa pc (c.allAligned i hi)

private theorem landingDisabled (c : FullContext) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem readMapped (c : FullContext) {s : RAMMachine} (reg : regidx)
    (pointer immediate a : Address) (address : pointer + immediate = a)
    (which : a = c.p.spacePtr)
    (aligned : a.toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map a 8)) s := by
  rw [which] at address aligned ⊢
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 c.readScope c.readable
  have unm := c.platform.transformLoad _ _ _ frame.1 c.unmasked
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [address] at read

private theorem relativeDelta (base : Address) (n : Nat) :
    ((relativeAddress base n) - base).toNat = n % 2^64 := by
  rw [relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
  exact BitVec.toNat_ofNat _ _

private theorem relativeAdvance (base : Address) (n m : Nat) :
    relativeAddress base n + BitVec.ofNat 64 m = relativeAddress base (n+m) := by
  simp [relativeAddress, BitVec.add_assoc, BitVec.ofNat_add]

private theorem frameSet (c : FullContext) {s : RAMMachine}
    (h : ProtectedFrame c.footprint c.p.entry s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame c.footprint c.p.entry (put s reg value) :=
  frame_trans h (frame_put _ _ _ _ scratch)

private theorem bltuEffect (c : FullContext) {s : RAMMachine} (left right : Word)
    (imm : BitVec 13) (rs1 rs2 : BitVec 5) (off target : Nat)
    (atPC : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (lhs : (rX_bits (r rs1)).run s = .ok left s)
    (rhs : (rX_bits (r rs2)).run s = .ok right s)
    (dest : relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base target)
    (ht : target ∈ allOffsets) (frame : ProtectedFrame c.footprint c.p.entry s) :
    (execute_BTYPE imm (r rs2) (r rs1) .BLTU).run s = .ok (.Retire_Success ())
      (if left.toNat < right.toNat then put s .nextPC (relativeAddress c.p.base target) else s) := by
  have jump := permit_jump s _ (c.allAligned target ht) (zca_of_frame frame c.misa)
  simp only [execute_BTYPE, run_bind, lhs, rhs, run_pure, run_read s .PC _ atPC, dest, jump]
  by_cases h : left.toNat < right.toNat <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC _ atPC, dest, jump,
      RETIRE_SUCCESS]

private theorem branchOffset (c : FullContext) (off count : Nat) (imm : BitVec 13)
    (positive : sign_extend (m := 64) imm = BitVec.ofNat 64 count) :
    relativeAddress c.p.base off + sign_extend (m := 64) imm = relativeAddress c.p.base (off + count) := by
  rw [positive, relativeAdvance]

private theorem readReg11 (s : RAMMachine) (a : Word) (h : s.regs.get? .x11 = some a) :
    (rX_bits (r 11)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 _ h]

private theorem readReg13 (s : RAMMachine) (a : Word) (h : s.regs.get? .x13 = some a) :
    (rX_bits (r 13)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 _ h]

private theorem readConnection (c : FullContext) {s : RAMMachine} (reg : regidx)
    (pointer immediate offset : Address) (address : pointer + immediate = c.p.conn + offset)
    (which : offset ∈ [varianceOffset, smoothOffset, delayOffset, countOffset])
    (aligned : (c.p.conn + offset).toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map (c.p.conn + offset) 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 (c.connScope offset which) (c.connReadable offset which)
  have unm := c.platform.transformLoad _ _ _ frame.1 (c.connUnmasked offset which)
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [address] at read

private theorem alignAdd (pointer offset : Address)
    (p : pointer.toNat % 8 = 0) (o : offset.toNat % 8 = 0) : (pointer + offset).toNat % 8 = 0 := by
  simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide, Nat.add_mod, p, o]

private theorem readReg10 (s : RAMMachine) (a : Word) (h : s.regs.get? .x10 = some a) :
    (rX_bits (r 10)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ h]

private theorem readReg14 (s : RAMMachine) (a : Word) (h : s.regs.get? .x14 = some a) :
    (rX_bits (r 14)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 _ h]

private theorem readReg15 (s : RAMMachine) (a : Word) (h : s.regs.get? .x15 = some a) :
    (rX_bits (r 15)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 _ h]

private theorem decode8 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x7ff50793).run s = .ok (.ITYPE (2047, r 10, r 15, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x0e97b683).run s = .ok (.LOAD (233, r 15, r 13, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x03e6d713).run s = .ok (.SHIFTIOP (62, r 13, r 14, .SRLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe731).run s = .ok (.C_BNEZ (38, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem traceSkip (c : FullContext) (s : RAMMachine) (off : Nat)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (skip : off % 2^64 ∉ ([0,12,34,52,66,90] : List Nat)) :
    observeFull c.p.base s = some (relativeAddress c.p.base off, none, none) := by
  simp only [observeFull, pc, bind, Option.bind, relativeDelta]
  split
  all_goals first | rfl | simp_all


private structure Ready (c : FullContext) (s : RAMMachine) (site : Nat) : Prop where
  frame : ProtectedFrame c.footprint c.p.entry s
  regs : ∀ reg, Preserved reg → s.regs.get? reg = c.p.entry.regs.get? reg
  mem : s.mem = c.p.entry.mem
  pc : s.regs.get? .PC = some (relativeAddress c.p.base site)

private def stage (c : FullContext) (s : RAMMachine) (i width : Nat) :=
  put s .nextPC (relativeAddress c.p.base i + BitVec.ofNat 64 width)

private def nextAt (c : FullContext) (s : RAMMachine) (i : Nat) :=
  put s .PC (relativeAddress c.p.base i)

private theorem readyPut (c : FullContext) {s : RAMMachine} (i : Nat) (h : Ready c s i)
    (reg : Register) (word : RegisterType reg) (scratch : ScratchRegister reg) (changed : ¬ Preserved reg)
    (notPC : reg ≠ .PC) : Ready c (put s reg word) i := by
  refine ⟨frameSet c h.frame reg word scratch, ?_, h.mem, ?_⟩
  · intro q hq
    rw [read_put_other _ _ _ _ (fun eq => changed (Eq.mp (congrArg Preserved eq) hq))]
    exact h.regs q hq
  · rw [read_put_other _ _ _ _ (Ne.symm notPC)]
    exact h.pc

private theorem readyStage (c : FullContext) {s : RAMMachine} {i : Nat} (h : Ready c s i)
    (width : Nat) : Ready c (stage c s i width) i :=
  readyPut c i h .nextPC _ (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)

private theorem readyAt (c : FullContext) {s : RAMMachine} {i : Nat} (h : Ready c s i)
    (dst : Nat) : Ready c (nextAt c s dst) dst := by
  refine ⟨frameSet c h.frame .PC _ (by simp [ScratchRegister]), ?_, h.mem, read_put _ _ _⟩
  intro q hq
  unfold nextAt
  rw [read_put_other _ _ _ _ hq.1]
  exact h.regs q hq

private theorem nextStraight (c : FullContext) (s : RAMMachine) (i width : Nat) :
    (stage c s i width).regs.get? .nextPC = some (relativeAddress c.p.base (i + width)) := by
  unfold stage
  rw [read_put, relativeAdvance]


private theorem join {base : Word} {s q t : RAMMachine} {a b : List Event}
    (head : FetchedFull base s a q) (tail : FetchedFull base q b t) :
    FetchedFull base s (a ++ b) t := by
  induction head with
  | done => exact tail
  | next obs step _ ih => exact .next obs step (ih tail)

private theorem replayBase (c : FullContext) (s after : RAMMachine) (i dst : Nat) (inst : instruction)
    (h : Ready c s i) (there : i ∈ allOffsets) (extent : i+4 ≤ bytes.length)
    (kind : isRVC (halfword i) = false)
    (dec : (encdec_backwards (halfword (i+2) ++ halfword i)).run s = .ok inst s)
    (obs : observeFull c.p.base s = some event)
    (execute : (executeFull inst).run (stage c s i 4) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (relativeAddress c.p.base dst)) :
    FetchedFull c.p.base s [event] (nextAt c after dst) := by
  have image := fetchAt c i there h.frame h.pc
  simp only [kind, Bool.false_eq_true, if_false, highHalf, if_pos extent] at image
  exact .next obs (retire_base executeFull _ _ _ _ h.pc image dec execute next) (.done _)

private theorem replayCompressed (c : FullContext) (s after : RAMMachine) (i dst : Nat) (inst : instruction)
    (h : Ready c s i) (there : i ∈ allOffsets) (kind : isRVC (halfword i) = true)
    (dec : (encdec_compressed_backwards (halfword i)).run s = .ok inst s)
    (obs : observeFull c.p.base s = some event)
    (execute : (executeFull inst).run (stage c s i 2) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (relativeAddress c.p.base dst)) :
    FetchedFull c.p.base s [event] (nextAt c after dst) := by
  have image := fetchAt c i there h.frame h.pc
  simp only [kind, if_true] at image
  exact .next obs (retire_compressed executeFull _ _ _ _ h.pc image dec execute next) (.done _)

private theorem readReg16 (s : RAMMachine) (a : Word) (h : s.regs.get? .x16 = some a) :
    (rX_bits (r 16)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 _ h]

private theorem readZero (s : RAMMachine) : (rX_bits (r 0)).run s = .ok 0 s := rfl

private theorem executeLoad (s t : RAMMachine) (rs rd : regidx) (imm : BitVec 12) (data : Word)
    (read : (vmem_read rs (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok data) s) (write : (wX_bits rd data).run s = .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits rd (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  simp only [run_bind, write, run_pure, RETIRE_SUCCESS]

private def branchCond (lhs rhs : Word) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

private theorem executeBranch (s : RAMMachine) (pc : Address) (imm : BitVec 13) (rs1 rs2 : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s)
    (right : (rX_bits rs2).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (op : bop) (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE) :
    (execute_BTYPE imm rs2 rs1 op).run s =
      .ok (.Retire_Success ()) (if branchCond lhs rhs op then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  rcases supported with rfl | rfl | rfl | rfl
  all_goals
    simp only [execute_BTYPE, run_bind, left, right, run_pure, zopz0zI_u, zopz0zKzJ_u,
      Sail.BitVec.toNatInt, branchCond]
    split <;> rename_i h <;>
      simp [h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]
    all_goals first
      | change decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change ¬ decide ((rhs.toNat : Int) ≤ (lhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega
      | change ¬ decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = true at h
        simp only [decide_eq_true_eq] at h
        omega


private theorem decode22 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 22)).run s = .ok (.C_SLLI (2, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode24 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (24+2) ++ halfword 24)).run s = .ok (.ITYPE (1000, r 0, r 14, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode28 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (28+2) ++ halfword 28)).run s = .ok (.BTYPE (6, r 14, r 13, .BGEU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode32 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 32)).run s = .ok (.C_MV (r 13, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode34 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (34+2) ++ halfword 34)).run s = .ok (.LOAD (225, r 15, r 14, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode38 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (38+2) ++ halfword 38)).run s = .ok (.RTYPE (r 14, r 13, r 16, .ADD)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode42 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (42+2) ++ halfword 42)).run s = .ok (.BTYPE (54, r 13, r 16, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode46 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 46)).run s = .ok (.C_LI (2, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode48 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (48+2) ++ halfword 48)).run s = .ok (.BTYPE (18, r 14, r 11, .BNE)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode52 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (52+2) ++ halfword 52)).run s = .ok (.LOAD (49, r 15, r 14, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode56 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (56+2) ++ halfword 56)).run s = .ok (.RTYPE (r 14, r 16, r 13, .ADD)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode60 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (60+2) ++ halfword 60)).run s = .ok (.BTYPE (36, r 16, r 13, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode64 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 64)).run s = .ok (.C_MV (r 16, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode66 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (66+2) ++ halfword 66)).run s = .ok (.LOAD (249, r 15, r 14, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode70 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 70)).run s = .ok (.C_LI (16, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode72 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (72+2) ++ halfword 72)).run s = .ok (.BTYPE (6, r 14, r 13, .BGEU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode76 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 76)).run s = .ok (.C_MV (r 14, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode78 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (78+2) ++ halfword 78)).run s = .ok (.RTYPE (r 14, r 16, r 13, .SLL)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode82 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (82+2) ++ halfword 82)).run s = .ok (.RTYPE (r 14, r 13, r 14, .SRL)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode86 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword (86+2) ++ halfword 86)).run s = .ok (.BTYPE (10, r 16, r 14, .BNE)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode90 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 90)).run s = .ok (.C_SD (0, cr 4, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode92 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 92)).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode94 (s : RAMMachine)
    (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 94)).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decodeRegister, pauseEnabled, feature, ↓reduceIte]
  rfl

private def altered (c : FullContext) (s : RAMMachine) (i width : Nat)
    (reg : Register) (v : RegisterType reg) : RAMMachine :=
  nextAt c (put (stage c s i width) reg v) (i+width)

private theorem alteredReady {c : FullContext} {s : RAMMachine} {i : Nat} (h : Ready c s i)
    (width : Nat) (reg : Register) (v : RegisterType reg)
    (scratch : ScratchRegister reg) (changed : ¬ Preserved reg) (notPC : reg ≠ .PC) :
    Ready c (altered c s i width reg v) (i+width) :=
  readyAt c (readyPut c i (readyStage c h width) reg v scratch changed notPC) (i+width)

private theorem alteredOwn (c : FullContext) (s : RAMMachine) (i width : Nat)
    (reg : Register) (v : RegisterType reg) (hp : reg ≠ .PC) :
    (altered c s i width reg v).regs.get? reg = some v := by
  simp only [altered, nextAt, read_put_other _ _ _ _ hp, read_put]

private theorem alteredSame (c : FullContext) (s : RAMMachine) (i width : Nat)
    (reg : Register) (v : RegisterType reg) (read : Register)
    (hp : read ≠ .PC) (hn : read ≠ .nextPC) (hr : read ≠ reg) :
    (altered c s i width reg v).regs.get? read = s.regs.get? read := by
  simp only [altered, nextAt, stage, read_put_other _ _ _ _ hp,
    read_put_other _ _ _ _ hn, read_put_other _ _ _ _ hr]

private theorem stageRead {c : FullContext} {s : RAMMachine} {i width : Nat} {reg : Register}
    (hn : reg ≠ .nextPC) {v : RegisterType reg} (atReg : s.regs.get? reg = some v) :
    (stage c s i width).regs.get? reg = some v :=
  (read_put_other _ _ _ _ hn).trans atReg

private theorem straightBase (c : FullContext) (s : RAMMachine) (i : Nat) (inst : instruction)
    (reg : Register) (v : RegisterType reg) (hn : reg ≠ .nextPC)
    (h : Ready c s i) (there : i ∈ allOffsets) (extent : i+4 ≤ bytes.length)
    (kind : isRVC (halfword i) = false)
    (dec : (encdec_backwards (halfword (i+2) ++ halfword i)).run s = .ok inst s)
    (obs : observeFull c.p.base s = some event)
    (effect : (executeFull inst).run (stage c s i 4) = .ok (.Retire_Success ()) (put (stage c s i 4) reg v)) :
    FetchedFull c.p.base s [event] (altered c s i 4 reg v) := by
  apply replayBase c s _ i (i+4) inst h there extent kind dec obs effect
  rw [read_put_other _ _ _ _ (Ne.symm hn)]
  exact nextStraight c s i 4

private theorem straightCompressed (c : FullContext) (s : RAMMachine) (i : Nat) (inst : instruction)
    (reg : Register) (v : RegisterType reg) (hn : reg ≠ .nextPC)
    (h : Ready c s i) (there : i ∈ allOffsets) (kind : isRVC (halfword i) = true)
    (dec : (encdec_compressed_backwards (halfword i)).run s = .ok inst s)
    (obs : observeFull c.p.base s = some event)
    (effect : (executeFull inst).run (stage c s i 2) = .ok (.Retire_Success ()) (put (stage c s i 2) reg v)) :
    FetchedFull c.p.base s [event] (altered c s i 2 reg v) := by
  apply replayCompressed c s _ i (i+2) inst h there kind dec obs effect
  rw [read_put_other _ _ _ _ (Ne.symm hn)]
  exact nextStraight c s i 2

private def branched (c : FullContext) (s : RAMMachine) (i dst width : Nat) (take : Bool) : RAMMachine :=
  let starting := stage c s i width
  if take then nextAt c (put starting .nextPC (relativeAddress c.p.base dst)) dst
  else nextAt c starting (i+width)

private theorem branchedReady {c : FullContext} {s : RAMMachine} {i : Nat} (h : Ready c s i)
    (dst width : Nat) (take : Bool) :
    Ready c (branched c s i dst width take) (if take then dst else i+width) := by
  unfold branched
  split
  · exact readyAt c (readyPut c i (readyStage c h width) .nextPC _
      (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)) dst
  · exact readyAt c (readyStage c h width) (i+width)

private theorem branchedSame (c : FullContext) (s : RAMMachine) (i dst width : Nat) (take : Bool)
    (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) :
    (branched c s i dst width take).regs.get? reg = s.regs.get? reg := by
  unfold branched
  split <;> simp [nextAt, stage, read_put_other _ _ _ _ hp, read_put_other _ _ _ _ hn]

private theorem branchBase (c : FullContext) (s : RAMMachine) (i dst : Nat)
    (imm : BitVec 13) (op : bop) (rs1 rs2 : regidx) (lhs rhs : Word) (take : Bool)
    (h : Ready c s i) (there : i ∈ allOffsets) (inImage : i+4 ≤ bytes.length)
    (form : isRVC (halfword i) = false)
    (dec : (encdec_backwards (halfword (i+2) ++ halfword i)).run s = .ok (.BTYPE (imm, rs2, rs1, op)) s)
    (plain : i % 2^64 ∉ ([0,12,34,52,66,90] : List Nat))
    (goes : dst ∈ allOffsets)
    (dest : relativeAddress c.p.base i + sign_extend (m := 64) imm = relativeAddress c.p.base dst)
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (test : branchCond lhs rhs op = take)
    (left : (rX_bits rs1).run (stage c s i 4) = .ok lhs (stage c s i 4))
    (right : (rX_bits rs2).run (stage c s i 4) = .ok rhs (stage c s i 4)) :
    FetchedFull c.p.base s [pureEvent c i] (branched c s i dst 4 take) := by
  let a := stage c s i 4
  have atPC : a.regs.get? .PC = some (relativeAddress c.p.base i) := (readyStage c h 4).pc
  have aligned := c.allAligned dst goes
  rw [← dest] at aligned
  have exe := executeBranch a _ imm rs1 rs2 lhs rhs atPC left right aligned
    (zca_of_frame (readyStage c h 4).frame c.misa) op supported
  rw [test, dest] at exe
  have dispatch :
      (executeFull (.BTYPE (imm, rs2, rs1, op))).run (stage c s i 4) =
        .ok (.Retire_Success ()) (if take then put a .nextPC (relativeAddress c.p.base dst) else a) := exe
  cases take
  · simp only [Bool.false_eq_true, if_false] at dispatch
    exact replayBase c s a i (i+4) _ h there inImage form dec
      (traceSkip c s i h.pc plain) dispatch (nextStraight c s i 4)
  · simp only [if_true] at dispatch
    exact replayBase c s _ i dst _ h there inImage form dec
      (traceSkip c s i h.pc plain) dispatch (read_put _ _ _)



private theorem reachVarianceOK (c : FullContext) (valid : (inputs c.toContext).space.toNat ≤ 2)
    (fits : (inputs c.toContext).variance >>> (62 : Nat) = 0) :
    ∃ q, FetchedFull c.p.base c.p.entry (firstTrace c) q ∧ Ready c q 22 ∧
      q.regs.get? .x11 = some (inputs c.toContext).space ∧
      q.regs.get? .x13 = some (inputs c.toContext).variance ∧
      q.regs.get? .x15 = some (c.p.conn + 2047) := by
  let space := (inputs c.toContext).space
  let addressAt := relativeAddress c.p.base
  let q0 := c.p.entry
  have frame0 : ProtectedFrame c.footprint q0 q0 := frame_refl _ _
  have pc0 : q0.regs.get? .PC = some (addressAt 0) := by simpa [q0, addressAt, relativeAddress] using c.pc

  let s0 := put q0 .nextPC (addressAt 0 + 2#64)
  let e0 := put s0 .x11 space
  let q2 := put e0 .PC (addressAt 2)
  have sf0 := frameSet c frame0 .nextPC (addressAt 0 + 2#64) (by simp [ScratchRegister])
  have ef0 := frameSet c sf0 .x11 space (by simp [ScratchRegister])
  have frame2 := frameSet c ef0 .PC (addressAt 2) (by simp [ScratchRegister])
  have pc2 : q2.regs.get? .PC = some (addressAt 2) := read_put _ .PC _
  have fetch0 : (fetch ()).run q0 = .ok (.F_RVC 0x618c) q0 := by
    rw [fetchAt c 0 (by decide) frame0 pc0]
    rfl
  have exe0 : (executeFull (.C_LD (0, cr 3, cr 3))).run s0 = .ok (.Retire_Success ()) e0 := by
    have hsrc : s0.regs.get? .x11 = some c.p.spacePtr := by
      simp [s0, q0, put, Std.ExtDHashMap.get?_insert, c.space]
    have access := readMapped c (r 11) c.p.spacePtr 0 c.p.spacePtr (by simp)
      rfl c.spaceExtent.1 sf0 (readReg11 s0 _ hsrc)
    change (execute_LOAD 0 (r 11) (r 11) false 8).run s0 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s0 = .ok () s0 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next0 : e0.regs.get? .nextPC = some (addressAt 2) := by
    simp [e0, s0, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step0 : (retireFetched executeFull).run q0 = .ok true q2 :=
    retire_compressed executeFull 0x618c (.C_LD (0, cr 3, cr 3)) (addressAt 0) (addressAt 2) pc0 fetch0
      (decode0 q0 (zca_of_frame frame0 c.misa)) exe0 next0

  let s2 := put q2 .nextPC (addressAt 2 + 2#64)
  let e2 := put s2 .x13 2
  let q4 := put e2 .PC (addressAt 4)
  have sf2 := frameSet c frame2 .nextPC (addressAt 2 + 2#64) (by simp [ScratchRegister])
  have ef2 := frameSet c sf2 .x13 2 (by simp [ScratchRegister])
  have frame4 := frameSet c ef2 .PC (addressAt 4) (by simp [ScratchRegister])
  have pc4 : q4.regs.get? .PC = some (addressAt 4) := read_put _ .PC _
  have fetch2 : (fetch ()).run q2 = .ok (.F_RVC 0x4689) q2 := by
    rw [fetchAt c 2 (by decide) frame2 pc2]
    rfl
  have exe2 : (executeFull (.C_LI (2, r 13))).run s2 = .ok (.Retire_Success ()) e2 := rfl
  have next2 : e2.regs.get? .nextPC = some (addressAt 4) := by
    simp [e2, s2, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step2 : (retireFetched executeFull).run q2 = .ok true q4 :=
    retire_compressed executeFull 0x4689 (.C_LI (2, r 13)) (addressAt 2) (addressAt 4) pc2 fetch2
      (decode2 q2 (zca_of_frame frame2 c.misa)) exe2 next2

  let s4 := put q4 .nextPC (addressAt 4 + 4#64)
  let q8 := put s4 .PC (addressAt 8)
  have sf4 := frameSet c frame4 .nextPC (addressAt 4 + 4#64) (by simp [ScratchRegister])
  have frame8 := frameSet c sf4 .PC (addressAt 8) (by simp [ScratchRegister])
  have pc8 : q8.regs.get? .PC = some (addressAt 8) := read_put _ .PC _
  have fetch4 : (fetch ()).run q4 = .ok (.F_Base 0x04b6ee63) q4 := by
    rw [fetchAt c 4 (by decide) frame4 pc4]
    simp only [highHalf, show 4 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe4 : (executeFull (.BTYPE (92, r 11, r 13, .BLTU))).run s4 =
      .ok (.Retire_Success ()) s4 := by
    have lhs := readReg13 s4 2 (by simp [s4, q4, e2, s2, put, Std.ExtDHashMap.get?_insert])
    have rhs := readReg11 s4 space (by simp [s4, q4, e2, s2, q2, e0, s0, put, Std.ExtDHashMap.get?_insert])
    have effect := bltuEffect c 2 space 92 13 11 4 96
      (by simp [s4, q4, addressAt, put, Std.ExtDHashMap.get?_insert]) lhs rhs
      (branchOffset c 4 92 92 rfl) (by decide) sf4
    change _ = EStateM.Result.ok (ExecutionResult.Retire_Success ())
      (if 2 < space.toNat then put s4 .nextPC (addressAt 96) else s4) at effect
    have notBad : ¬ 2 < space.toNat := by change ¬ 2 < (inputs c.toContext).space.toNat; omega
    rw [if_neg notBad] at effect
    exact effect
  have next4 : s4.regs.get? .nextPC = some (addressAt 8) := by
    have add : addressAt 4 + 4#64 = addressAt 8 := relativeAdvance c.p.base 4 4
    exact add ▸ read_put q4 .nextPC (addressAt 4 + 4#64)
  have step4 : (retireFetched executeFull).run q4 = .ok true q8 :=
    retire_base executeFull 0x04b6ee63 (.BTYPE (92, r 11, r 13, .BLTU)) (addressAt 4) (addressAt 8) pc4 fetch4
      (decode4 q4 (landingDisabled c frame4)) exe4 next4

  let s8 := put q8 .nextPC (addressAt 8 + 4#64)
  let biased := c.p.conn + 2047
  let e8 := put s8 .x15 biased
  let q12 := put e8 .PC (addressAt 12)
  have sf8 := frameSet c frame8 .nextPC (addressAt 8 + 4#64) (by simp [ScratchRegister])
  have ef8 := frameSet c sf8 .x15 biased (by simp [ScratchRegister])
  have frame12 := frameSet c ef8 .PC (addressAt 12) (by simp [ScratchRegister])
  have pc12 : q12.regs.get? .PC = some (addressAt 12) := read_put _ .PC _
  have fetch8 : (fetch ()).run q8 = .ok (.F_Base 0x7ff50793) q8 := by
    rw [fetchAt c 8 (by decide) frame8 pc8]
    simp only [highHalf, show 8 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe8 : (executeFull (.ITYPE (2047, r 10, r 15, .ADDI))).run s8 = .ok (.Retire_Success ()) e8 := by
    have connAt : s8.regs.get? .x10 = some c.p.conn := by
      simp [s8, q8, s4, q4, e2, s2, q2, e0, s0, q0, put, Std.ExtDHashMap.get?_insert, c.conn]
    change (execute_ITYPE 2047 (r 10) (r 15) .ADDI).run s8 = _
    simp only [execute_ITYPE, run_bind, run_pure, readReg10 s8 _ connAt]
    rfl
  have next8 : e8.regs.get? .nextPC = some (addressAt 12) := by
    simp [e8, s8, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step8 : (retireFetched executeFull).run q8 = .ok true q12 :=
    retire_base executeFull 0x7ff50793 (.ITYPE (2047, r 10, r 15, .ADDI)) (addressAt 8) (addressAt 12)
      pc8 fetch8 (decode8 q8 (landingDisabled c frame8)) exe8 next8

  let variance := (inputs c.toContext).variance
  let s12 := put q12 .nextPC (addressAt 12 + 4#64)
  let e12 := put s12 .x13 variance
  let q16 := put e12 .PC (addressAt 16)
  have sf12 := frameSet c frame12 .nextPC (addressAt 12 + 4#64) (by simp [ScratchRegister])
  have ef12 := frameSet c sf12 .x13 variance (by simp [ScratchRegister])
  have frame16 := frameSet c ef12 .PC (addressAt 16) (by simp [ScratchRegister])
  have pc16 : q16.regs.get? .PC = some (addressAt 16) := read_put _ .PC _
  have fetch12 : (fetch ()).run q12 = .ok (.F_Base 0x0e97b683) q12 := by
    rw [fetchAt c 12 (by decide) frame12 pc12]
    simp only [highHalf, show 12 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe12 : (executeFull (.LOAD (233, r 15, r 13, false, 8))).run s12 = .ok (.Retire_Success ()) e12 := by
    have source : s12.regs.get? .x15 = some biased := by
      simp [s12, q12, e8, put, Std.ExtDHashMap.get?_insert]
    have ea : biased + 233#64 = c.p.conn + varianceOffset := by
      change (c.p.conn + 2047#64) + 233#64 = c.p.conn + 2280#64
      bv_omega
    have access := readConnection c (r 15) biased 233 varianceOffset ea (by decide)
      (alignAdd _ _ c.stateExtent.1 (by decide)) sf12 (readReg15 s12 _ source)
    change (execute_LOAD 233 (r 15) (r 13) false 8).run s12 = _
    have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s12 = .ok () s12 := rfl
    simp only [execute_LOAD, run_bind, width]
    erw [access]
    change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run _ = _
    rw [signed_word]
    rfl
  have next12 : e12.regs.get? .nextPC = some (addressAt 16) := by
    simp [e12, s12, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step12 : (retireFetched executeFull).run q12 = .ok true q16 :=
    retire_base executeFull 0x0e97b683 (.LOAD (233, r 15, r 13, false, 8)) (addressAt 12) (addressAt 16)
      pc12 fetch12 (decode12 q12 (landingDisabled c frame12)) exe12 next12

  let s16 := put q16 .nextPC (addressAt 16 + 4#64)
  let shifted := variance >>> (62 : Nat)
  let e16 := put s16 .x14 shifted
  let q20 := put e16 .PC (addressAt 20)
  have sf16 := frameSet c frame16 .nextPC (addressAt 16 + 4#64) (by simp [ScratchRegister])
  have ef16 := frameSet c sf16 .x14 shifted (by simp [ScratchRegister])
  have frame20 := frameSet c ef16 .PC (addressAt 20) (by simp [ScratchRegister])
  have pc20 : q20.regs.get? .PC = some (addressAt 20) := read_put _ .PC _
  have fetch16 : (fetch ()).run q16 = .ok (.F_Base 0x03e6d713) q16 := by
    rw [fetchAt c 16 (by decide) frame16 pc16]
    simp only [highHalf, show 16 + 4 ≤ bytes.length by decide, if_pos]
    rfl
  have exe16 : (executeFull (.SHIFTIOP (62, r 13, r 14, .SRLI))).run s16 = .ok (.Retire_Success ()) e16 := by
    have source : s16.regs.get? .x13 = some variance := by
      simp [s16, q16, e12, put, Std.ExtDHashMap.get?_insert]
    change (execute_SHIFTIOP 62 (r 13) (r 14) .SRLI).run s16 = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, readReg13 s16 _ source]
    rfl
  have next16 : e16.regs.get? .nextPC = some (addressAt 20) := by
    simp [e16, s16, addressAt, put, Std.ExtDHashMap.get?_insert, relativeAdvance]
  have step16 : (retireFetched executeFull).run q16 = .ok true q20 :=
    retire_base executeFull 0x03e6d713 (.SHIFTIOP (62, r 13, r 14, .SRLI)) (addressAt 16) (addressAt 20)
      pc16 fetch16 (decode16 q16 (landingDisabled c frame16)) exe16 next16


  let s20 := put q20 .nextPC (addressAt 20 + 2#64)
  let q22 := put s20 .PC (addressAt 22)
  have sf20 := frameSet c frame20 .nextPC (addressAt 20 + 2#64) (by simp [ScratchRegister])
  have frame22 := frameSet c sf20 .PC (addressAt 22) (by simp [ScratchRegister])
  have fetch20 : (fetch ()).run q20 = .ok (.F_RVC 0xe731) q20 := by
    rw [fetchAt c 20 (by decide) frame20 pc20]
    rfl
  have exe20 : (executeFull (.C_BNEZ (38, cr 6))).run s20 = .ok (.Retire_Success ()) s20 := by
    have source : s20.regs.get? .x14 = some shifted := by simp [s20, q20, e16, put, Std.ExtDHashMap.get?_insert]
    have atPC : s20.regs.get? .PC = some (addressAt 20) := by simp [s20, q20, put, Std.ExtDHashMap.get?_insert]
    have dest := branchOffset c 20 76 76 rfl
    have aligned := c.allAligned 96 (by decide)
    rw [← dest] at aligned
    have effect := executeBranch s20 (addressAt 20) 76 (r 14) (r 0) shifted 0 atPC
      (readReg14 s20 _ source) (readZero s20) aligned (zca_of_frame sf20 c.misa) .BNE (by simp)
    have shiftZero : shifted = 0#64 := fits
    simpa [branchCond, shiftZero] using effect
  have step20 : (retireFetched executeFull).run q20 = .ok true q22 :=
    retire_compressed executeFull 0xe731 (.C_BNEZ (38, cr 6)) (addressAt 20) (addressAt 22) pc20 fetch20
      (decode20 q20 (zca_of_frame frame20 c.misa)) exe20 (nextStraight c q20 20 2)
  refine ⟨q22, ?_, ⟨frame22, ?_, rfl, read_put _ _ _⟩, ?_, ?_, ?_⟩
  · unfold firstTrace
    refine FetchedFull.next (t := q2) ?_ step0 ?_
    · change observeFull c.p.base c.p.entry = _
      simp only [observeFull, c.pc, bind, Option.bind, BitVec.sub_self, BitVec.toNat_zero, c.space]
      simp [addressAt, relativeAddress]
    refine .next (traceSkip c q2 2 pc2 (by decide)) step2 ?_
    refine .next (traceSkip c q4 4 pc4 (by decide)) step4 ?_
    refine .next (traceSkip c q8 8 pc8 (by decide)) step8 ?_
    refine .next (t := q16) ?_ step12 ?_
    · have at12 : q12.regs.get? .PC = some (relativeAddress c.p.base 12) := pc12
      simp only [observeFull, at12, bind, Option.bind, relativeDelta]
      change (do
        let a ← q12.regs.get? .x15
        pure (addressAt 12, some (a + 233, 8), none)) = _
      have biasRead : q12.regs.get? .x15 = some biased := by
        simp [q12, e8, put, Std.ExtDHashMap.get?_insert]
      rw [biasRead]
      change some (addressAt 12, some ((c.p.conn + 2047#64) + 233#64, 8), none) =
        some (addressAt 12, some (c.p.conn + 2280#64, 8), none)
      rw [BitVec.add_assoc]
      rfl
    exact .next (traceSkip c q16 16 pc16 (by decide)) step16
      (.next (traceSkip c q20 20 pc20 (by decide)) step20 (.done q22))
  · intro reg h
    obtain ⟨hp, hn, h10, h11, h13, h14, h15, h16⟩ := h
    simp only [q22, s20, q20, e16, s16, q16, e12, s12, q12, e8, s8, q8, s4, q4, e2, s2, q2, e0, s0, q0,
      read_put_other _ .PC reg _ hp, read_put_other _ .nextPC reg _ hn,
      read_put_other _ .x11 reg _ h11, read_put_other _ .x13 reg _ h13,
      read_put_other _ .x14 reg _ h14, read_put_other _ .x15 reg _ h15]
  · simp [q22, s20, q20, e16, s16, q16, e12, s12, q12, e8, s8, q8, s4, q4, e2, s2, q2, e0,
      put, Std.ExtDHashMap.get?_insert]
    rfl
  · simp [q22, s20, q20, e16, s16, q16, e12, put, Std.ExtDHashMap.get?_insert]
    rfl
  · simp [q22, s20, q20, e16, s16, q16, e12, s12, q12, e8, biased, put, Std.ExtDHashMap.get?_insert]

private theorem readConnAt (c : FullContext) (s : RAMMachine) (i : Nat) (disp : BitVec 12)
    (offset v : Word) (h : Ready c s i) (there : i ∈ allOffsets) (extent : i+4 ≤ bytes.length)
    (kind : isRVC (halfword i) = false)
    (dec : (encdec_backwards (halfword (i+2) ++ halfword i)).run s = .ok (.LOAD (disp, r 15, r 14, false, 8)) s)
    (atConn : s.regs.get? .x15 = some (c.p.conn + 2047))
    (observed : observeFull c.p.base s = some (relativeAddress c.p.base i, some (c.p.conn + offset, 8), none))
    (field : offset ∈ [varianceOffset, smoothOffset, delayOffset, countOffset])
    (align : offset.toNat % 8 = 0)
    (addr : (c.p.conn + 2047) + sign_extend (m := 64) disp = c.p.conn + offset)
    (data : v = mappedBytes c.map (c.p.conn + offset) 8) :
    FetchedFull c.p.base s [(relativeAddress c.p.base i, some (c.p.conn + offset, 8), none)]
      (altered c s i 4 .x14 v) := by
  apply straightBase c s i (.LOAD (disp, r 15, r 14, false, 8)) .x14 v (by decide)
    h there extent kind dec observed
  let a := stage c s i 4
  have load := readConnection c (r 15) (c.p.conn + 2047) (sign_extend (m := 64) disp) offset addr
    field (alignAdd _ _ c.stateExtent.1 align) (readyStage c h 4).frame
    (readReg15 a _ (stageRead (by decide) atConn))
  change (execute_LOAD disp (r 15) (r 14) false 8).run a = _
  apply executeLoad a _ (r 15) (r 14) disp v
  · rw [data]
    exact load
  · rfl




private theorem varianceFloor (c : FullContext) (s : RAMMachine) (ready : Ready c s 22)
    (var : s.regs.get? .x13 = some (inputs c.toContext).variance) :
    ∃ t, FetchedFull c.p.base s (floorTrace c) t ∧ Ready c t 34 ∧
      t.regs.get? .x13 = some (basePeriod (inputs c.toContext).variance) ∧
      t.regs.get? .x11 = s.regs.get? .x11 ∧ t.regs.get? .x15 = s.regs.get? .x15 := by
  let four := (inputs c.toContext).variance <<< (2 : Nat)
  let q24 := altered c s 22 2 .x13 four
  let q28 := altered c q24 24 4 .x14 1000
  have ready24 : Ready c q24 24 :=
    alteredReady ready 2 .x13 four (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have ready28 : Ready c q28 28 :=
    alteredReady ready24 4 .x14 1000 (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have step22 : FetchedFull c.p.base s [pureEvent c 22] q24 := by
    apply straightCompressed c s 22 (.C_SLLI (2, r 13)) .x13 four (by decide) ready
      (by decide) (by decide) (decode22 s (zca_of_frame ready.frame c.misa))
      (traceSkip c s 22 ready.pc (by decide))
    change (execute_SHIFTIOP 2 (r 13) (r 13) .SLLI).run (stage c s 22 2) = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, readReg13 _ _ (stageRead (by decide) var)]
    rfl
  have step24 : FetchedFull c.p.base q24 [pureEvent c 24] q28 := by
    apply straightBase c q24 24 (.ITYPE (1000, r 0, r 14, .ADDI)) .x14 1000 (by decide) ready24
      (by decide) (by decide) (by decide) (decode24 q24 (landingDisabled c ready24.frame))
      (traceSkip c q24 24 ready24.pc (by decide))
    rfl
  have left : q28.regs.get? .x13 = some four := by
    exact (alteredSame c q24 24 4 .x14 1000 .x13 (by decide) (by decide) (by decide)).trans
      (alteredOwn c s 22 2 .x13 four (by decide))
  have right : q28.regs.get? .x14 = some 1000 := alteredOwn c q24 24 4 .x14 _ (by decide)
  have old11 : q28.regs.get? .x11 = s.regs.get? .x11 :=
    (alteredSame c q24 24 4 .x14 1000 .x11 (by decide) (by decide) (by decide)).trans
      (alteredSame c s 22 2 .x13 four .x11 (by decide) (by decide) (by decide))
  have old15 : q28.regs.get? .x15 = s.regs.get? .x15 :=
    (alteredSame c q24 24 4 .x14 1000 .x15 (by decide) (by decide) (by decide)).trans
      (alteredSame c s 22 2 .x13 four .x15 (by decide) (by decide) (by decide))
  have observeBranch (take : Bool) (test : branchCond four 1000 .BGEU = take) :
      FetchedFull c.p.base q28 [pureEvent c 28] (branched c q28 28 34 4 take) :=
    branchBase c q28 28 34 6 .BGEU (r 13) (r 14) four 1000 take ready28 (by decide) (by decide)
      (by decide) (decode28 q28 (landingDisabled c ready28.frame)) (by decide) (by decide)
      (branchOffset c 28 6 6 rfl) (by simp) test
      (readReg13 _ _ (stageRead (by decide) left)) (readReg14 _ _ (stageRead (by decide) right))
  by_cases useFloor : four.toNat < granularity
  · have test : branchCond four 1000 .BGEU = false := by
      change decide (1000 ≤ four.toNat) = false
      exact decide_eq_false (by change four.toNat < 1000 at useFloor; omega)
    let q32 := branched c q28 28 34 4 false
    let q34 := altered c q32 32 2 .x13 1000
    have ready32 : Ready c q32 32 := branchedReady ready28 34 4 false
    have ready34 : Ready c q34 34 :=
      alteredReady ready32 2 .x13 1000 (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
    have move : FetchedFull c.p.base q32 [pureEvent c 32] q34 := by
      apply straightCompressed c q32 32 (.C_MV (r 13, r 14)) .x13 1000 (by decide) ready32
        (by decide) (by decide) (decode32 q32 (zca_of_frame ready32.frame c.misa))
        (traceSkip c q32 32 ready32.pc (by decide))
      change (execute_RTYPE (r 14) (r 0) (r 13) .ADD).run (stage c q32 32 2) = _
      have source := (branchedSame c q28 28 34 4 false .x14 (by decide) (by decide)).trans right
      have sourceM := readReg14 (stage c q32 32 2) _ (stageRead (by decide) source)
      simp only [execute_RTYPE, run_bind, run_pure, readZero, sourceM]
      rfl
    refine ⟨q34, ?_, ready34, ?_, ?_, ?_⟩
    · have floorTest : ((inputs c.toContext).variance <<< (2 : Nat)).toNat < granularity := useFloor
      simpa only [floorTrace, if_pos floorTest] using join step22 (join step24 (join (observeBranch false test) move))
    · have period : basePeriod (inputs c.toContext).variance = 1000 := by
        unfold basePeriod
        exact if_pos useFloor
      rw [period]
      exact alteredOwn c q32 32 2 .x13 _ (by decide)
    · exact (alteredSame c q32 32 2 .x13 1000 .x11 (by decide) (by decide) (by decide)).trans
        ((branchedSame c q28 28 34 4 false .x11 (by decide) (by decide)).trans old11)
    · exact (alteredSame c q32 32 2 .x13 1000 .x15 (by decide) (by decide) (by decide)).trans
        ((branchedSame c q28 28 34 4 false .x15 (by decide) (by decide)).trans old15)
  · have test : branchCond four 1000 .BGEU = true := by
      change decide (1000 ≤ four.toNat) = true
      exact decide_eq_true (by change ¬ four.toNat < 1000 at useFloor; omega)
    let q34 := branched c q28 28 34 4 true
    refine ⟨q34, ?_, branchedReady ready28 34 4 true, ?_, ?_, ?_⟩
    · have floorTest : ¬ ((inputs c.toContext).variance <<< (2 : Nat)).toNat < granularity := useFloor
      simpa only [floorTrace, if_neg floorTest] using join step22 (join step24 (observeBranch true test))
    · have period : basePeriod (inputs c.toContext).variance = four := by
        unfold basePeriod
        exact if_neg useFloor
      rw [period]
      exact (branchedSame c q28 28 34 4 true .x13 (by decide) (by decide)).trans left
    · exact (branchedSame c q28 28 34 4 true .x11 (by decide) (by decide)).trans old11
    · exact (branchedSame c q28 28 34 4 true .x15 (by decide) (by decide)).trans old15

private theorem connOffset (base : Word) (displacement offset : Word)
    (delta : 2047#64 + displacement = offset) :
    (base + 2047#64) + displacement = base + offset := by
  rw [BitVec.add_assoc, delta]

private theorem readAtConn (c : FullContext) (s : RAMMachine) (i : Nat) (offset imm : Word)
    (h : Ready c s i) (atBias : s.regs.get? .x15 = some (c.p.conn + 2047))
    (ea : (c.p.conn + 2047) + imm = c.p.conn + offset)
    (site : i = 34 ∧ imm = 225 ∨ i = 52 ∧ imm = 49 ∨ i = 66 ∧ imm = 249) :
    observeFull c.p.base s = some (relativeAddress c.p.base i, some (c.p.conn + offset, 8), none) := by
  rcases site with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [observeFull, h.pc, bind, Option.bind, relativeDelta]
    first
    | change (do let a ← s.regs.get? .x15; pure (_, some (a + 225, 8), none)) = _
    | change (do let a ← s.regs.get? .x15; pure (_, some (a + 49, 8), none)) = _
    | change (do let a ← s.regs.get? .x15; pure (_, some (a + 249, 8), none)) = _
    rw [atBias]
    change some (_, some ((c.p.conn + 2047) + _, 8), none) = _
    rw [ea]


private theorem afterSmooth (c : FullContext) (s : RAMMachine) (h : Ready c s 34)
    (v : s.regs.get? .x13 = some (basePeriod (inputs c.toContext).variance))
    (bias : s.regs.get? .x15 = some (c.p.conn + 2047)) :
    ∃ t, FetchedFull c.p.base s (smoothTrace c) t ∧ Ready c t 42 ∧
      t.regs.get? .x16 = some (smoothSum c) ∧
      t.regs.get? .x13 = s.regs.get? .x13 ∧ t.regs.get? .x11 = s.regs.get? .x11 ∧
      t.regs.get? .x15 = s.regs.get? .x15 := by
  let smooth := (inputs c.toContext).smooth
  let q38 := altered c s 34 4 .x14 smooth
  let q42 := altered c q38 38 4 .x16 (smoothSum c)
  have at38 : Ready c q38 38 :=
    alteredReady h 4 .x14 smooth (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have at42 : Ready c q42 42 :=
    alteredReady at38 4 .x16 (smoothSum c) (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have ea := connOffset c.p.conn 225 smoothOffset rfl
  have rd : FetchedFull c.p.base s [(relativeAddress c.p.base 34, some (c.p.conn + smoothOffset, 8), none)] q38 :=
    readConnAt c s 34 225 smoothOffset smooth h (by decide) (by decide) (by decide)
      (decode34 s (landingDisabled c h.frame)) bias (readAtConn c s 34 smoothOffset 225 h bias ea (by simp))
      (by decide) (by decide) ea rfl
  have add : FetchedFull c.p.base q38 [pureEvent c 38] q42 := by
    apply straightBase c q38 38 (.RTYPE (r 14, r 13, r 16, .ADD)) .x16 (smoothSum c) (by decide)
      at38 (by decide) (by decide) (by decide) (decode38 q38 (landingDisabled c at38.frame))
      (traceSkip c q38 38 at38.pc (by decide))
    let a := stage c q38 38 4
    have left := readReg13 a _ (stageRead (by decide)
      ((alteredSame c s 34 4 .x14 smooth .x13 (by decide) (by decide) (by decide)).trans v))
    have right := readReg14 a _ (stageRead (by decide) (alteredOwn c s 34 4 .x14 smooth (by decide)))
    change (execute_RTYPE (r 14) (r 13) (r 16) .ADD).run a = _
    simp only [execute_RTYPE, run_bind, run_pure, left, right]
    rfl
  refine ⟨q42, join rd add, at42, alteredOwn c q38 38 4 .x16 _ (by decide), ?_, ?_, ?_⟩
  all_goals
    exact (alteredSame c q38 38 4 .x16 _ _ (by decide) (by decide) (by decide)).trans
      (alteredSame c s 34 4 .x14 smooth _ (by decide) (by decide) (by decide))

private theorem reachSmoothTest (c : FullContext)
    (valid : (inputs c.toContext).space.toNat ≤ 2)
    (fits : (inputs c.toContext).variance >>> (62 : Nat) = 0) :
    ∃ t, FetchedFull c.p.base c.p.entry (firstTrace c ++ floorTrace c ++ smoothTrace c) t ∧
      Ready c t 42 ∧ t.regs.get? .x16 = some (smoothSum c) ∧
      t.regs.get? .x13 = some (basePeriod (inputs c.toContext).variance) ∧
      t.regs.get? .x11 = some (inputs c.toContext).space ∧
      t.regs.get? .x15 = some (c.p.conn + 2047) := by
  obtain ⟨q, front, at22, space, v, bias⟩ := reachVarianceOK c valid fits
  obtain ⟨u, middle, at34, spread, saves11, saves15⟩ := varianceFloor c q at22 v
  obtain ⟨t, tail, at42, sum, keep13, keep11, keep15⟩ := afterSmooth c u at34 spread (saves15.trans bias)
  exact ⟨t, join (join front middle) tail, at42, sum, keep13.trans spread,
    keep11.trans (saves11.trans space), keep15.trans (saves15.trans bias)⟩

private theorem smoothDecision (c : FullContext) (s : RAMMachine) (h : Ready c s 42)
    (sum : s.regs.get? .x16 = some (smoothSum c))
    (v : s.regs.get? .x13 = some (basePeriod (inputs c.toContext).variance)) :
    let take := decide ((smoothSum c).toNat < (basePeriod (inputs c.toContext).variance).toNat)
    FetchedFull c.p.base s [pureEvent c 42] (branched c s 42 96 4 take) := by
  apply branchBase c s 42 96 54 .BLTU (r 16) (r 13) (smoothSum c) (basePeriod (inputs c.toContext).variance)
    _ h (by decide) (by decide) (by decide) (decode42 s (landingDisabled c h.frame)) (by decide)
    (by decide) (branchOffset c 42 54 54 rfl) (by simp) rfl
    (readReg16 _ _ (stageRead (by decide) sum)) (readReg13 _ _ (stageRead (by decide) v))

private theorem returnAt (c : FullContext) (s : RAMMachine) (i : Nat)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base i))
    (regs : ∀ reg, Preserved reg → s.regs.get? reg = c.p.entry.regs.get? reg)
    (there : i ∈ allOffsets) (kind : isRVC (halfword i) = true)
    (dec : (encdec_compressed_backwards (halfword i)).run s = .ok (.C_JR (r 1)) s)
    (skip : i % 2^64 ∉ ([0,12,34,52,66,90] : List Nat))
    (ref : s.regs.get? .x10 = some (result (inputs c.toContext)).1) :
    ∃ t, FetchedFull c.p.base s [pureEvent c i] t ∧ t.mem = s.mem ∧ FullReturn c t := by
  let a := stage c s i 2
  let changed := put a .nextPC c.p.target
  let t := put changed .PC c.p.target
  have atReg : a.regs.get? .x1 = some c.p.target :=
    stageRead (by decide) ((regs .x1 (by simp [Preserved])).trans c.ra)
  have stageFrame : ProtectedFrame c.footprint c.p.entry a :=
    frameSet c frame .nextPC _ (by simp [ScratchRegister])
  have exe : (executeFull (.C_JR (r 1))).run a = .ok (.Retire_Success ()) changed :=
    run_link_return a _ _ atReg (read_put _ _ _) c.target
      (zca_of_frame stageFrame c.misa) (landingDisabled c stageFrame)
  have fetched := fetchAt c i there frame pc
  rw [if_pos kind] at fetched
  have step : (retireFetched executeFull).run s = .ok true t :=
    retire_compressed executeFull _ _ _ _ pc fetched dec exe (read_put a .nextPC c.p.target)
  refine ⟨t, .next (traceSkip c s i pc skip) step (.done t), rfl, read_put _ _ _, ?_, ?_⟩
  · exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans (stageRead (by decide) ref))
  · intro reg hp
    simp only [t, changed, a, stage, read_put_other _ .PC reg _ hp.1,
      read_put_other _ .nextPC reg _ hp.2.1]
    exact regs reg hp


private theorem failAt (c : FullContext) (s : RAMMachine) (h : Ready c s 96)
    (ref : result (inputs c.toContext) = (2, none)) :
    ∃ t, FetchedFull c.p.base s (failTrace c) t ∧ t.mem = c.p.entry.mem ∧ FullReturn c t := by
  let q98 := altered c s 96 2 .x10 2
  have ready98 : Ready c q98 98 :=
    alteredReady h 2 .x10 2 (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have step96 : FetchedFull c.p.base s [pureEvent c 96] q98 := by
    apply straightCompressed c s 96 (.C_LI (2, r 10)) .x10 2 (by decide) h (by decide) (by decide)
      (decode96 s (zca_of_frame h.frame c.misa)) (traceSkip c s 96 h.pc (by decide))
    rfl
  have status : q98.regs.get? .x10 = some (result (inputs c.toContext)).1 := by
    rw [ref]
    exact alteredOwn c s 96 2 .x10 _ (by decide)
  obtain ⟨t, tail, mem, ret⟩ := returnAt c q98 98 ready98.frame ready98.pc ready98.regs (by decide) (by decide)
    (decode98 q98 (zca_of_frame ready98.frame c.misa)) (by decide) status
  exact ⟨t, join step96 tail, mem.trans ready98.mem, ret⟩


private theorem routeDelay (c : FullContext) (s : RAMMachine) (h : Ready c s 42)
    (sum : s.regs.get? .x16 = some (smoothSum c))
    (v : s.regs.get? .x13 = some (basePeriod (inputs c.toContext).variance))
    (space : s.regs.get? .x11 = some (inputs c.toContext).space)
    (bias : s.regs.get? .x15 = some (c.p.conn + 2047))
    (smoothFits : ¬ (smoothSum c).toNat < (basePeriod (inputs c.toContext).variance).toNat) :
    ∃ t, FetchedFull c.p.base s (routeTrace c) t ∧
      Ready c t (if (inputs c.toContext).space = 2 then 52 else 66) ∧
      t.regs.get? .x16 = some (smoothSum c) ∧ t.regs.get? .x15 = some (c.p.conn + 2047) := by
  let q46 := branched c s 42 96 4 false
  let q48 := altered c q46 46 2 .x14 2
  have at46 : Ready c q46 46 := branchedReady h 96 4 false
  have at48 : Ready c q48 48 :=
    alteredReady at46 2 .x14 2 (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have front : FetchedFull c.p.base s [pureEvent c 42] q46 := by
    simpa only [decide_eq_false smoothFits] using smoothDecision c s h sum v
  have middle : FetchedFull c.p.base q46 [pureEvent c 46] q48 := by
    apply straightCompressed c q46 46 (.C_LI (2, r 14)) .x14 2 (by decide) at46 (by decide) (by decide)
      (decode46 q46 (zca_of_frame at46.frame c.misa)) (traceSkip c q46 46 at46.pc (by decide))
    rfl
  let w := (inputs c.toContext).space
  let t := branched c q48 48 66 4 (decide (w ≠ 2))
  have on48 (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) (hr : reg ≠ .x14) :
      q48.regs.get? reg = s.regs.get? reg :=
    (alteredSame c q46 46 2 .x14 2 reg hp hn hr).trans (branchedSame c s 42 96 4 false reg hp hn)
  have bne : branchCond w 2 .BNE = decide (w ≠ 2) := by
    change (!(w == (OfNat.ofNat 2 : Word))) = _
    by_cases eq : w = 2
    · simp [eq]
    · rw [beq_eq_false_iff_ne.mpr eq, decide_eq_true eq]
      rfl
  have tail : FetchedFull c.p.base q48 [pureEvent c 48] t :=
    branchBase c q48 48 66 18 .BNE (r 11) (r 14) w 2 (decide (w ≠ 2)) at48
      (by decide) (by decide) (by decide) (decode48 q48 (landingDisabled c at48.frame))
      (by decide) (by decide) (branchOffset c 48 18 18 rfl) (by simp) bne
      (readReg11 _ _ (stageRead (by decide) ((on48 .x11 (by decide) (by decide) (by decide)).trans space)))
      (readReg14 _ _ (stageRead (by decide) (alteredOwn c q46 46 2 .x14 _ (by decide))))
  have index : (if decide (w ≠ 2) then 66 else 48+4) = (if (inputs c.toContext).space = 2 then 52 else 66) := by
    by_cases app : (inputs c.toContext).space = 2
    · have app' : w = 2 := app
      simp only [if_pos app, decide_eq_false (Classical.not_not.mpr app'), Bool.false_eq_true, if_false]
    · have app' : w ≠ 2 := app
      simp only [if_neg app, decide_eq_true app', if_true]
  refine ⟨t, join front (join middle tail), index ▸ branchedReady at48 66 4 _, ?_, ?_⟩
  · exact (branchedSame c q48 48 66 4 _ .x16 (by decide) (by decide)).trans
      ((on48 .x16 (by decide) (by decide) (by decide)).trans sum)
  · exact (branchedSame c q48 48 66 4 _ .x15 (by decide) (by decide)).trans
      ((on48 .x15 (by decide) (by decide) (by decide)).trans bias)

private theorem addDelay (c : FullContext) (s : RAMMachine) (h : Ready c s 52)
    (app : (inputs c.toContext).space = 2)
    (sum : s.regs.get? .x16 = some (smoothSum c)) (bias : s.regs.get? .x15 = some (c.p.conn + 2047)) :
    ∃ t, FetchedFull c.p.base s (delayTrace c) t ∧
      Ready c t (if (delaySum c).toNat < (smoothSum c).toNat then 96 else 64) ∧
      t.regs.get? .x13 = some (delaySum c) ∧ t.regs.get? .x15 = some (c.p.conn + 2047) := by
  let delay := (inputs c.toContext).delay
  let q56 := altered c s 52 4 .x14 delay
  let q60 := altered c q56 56 4 .x13 (delaySum c)
  have at56 : Ready c q56 56 :=
    alteredReady h 4 .x14 delay (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have at60 : Ready c q60 60 :=
    alteredReady at56 4 .x13 (delaySum c) (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have ea := connOffset c.p.conn 49 delayOffset rfl
  have read : FetchedFull c.p.base s [(relativeAddress c.p.base 52, some (c.p.conn + delayOffset, 8), none)] q56 :=
    readConnAt c s 52 49 delayOffset delay h (by decide) (by decide) (by decide)
      (decode52 s (landingDisabled c h.frame)) bias (readAtConn c s 52 delayOffset 49 h bias ea (by simp))
      (by decide) (by decide) ea rfl
  have old16 : q56.regs.get? .x16 = some (smoothSum c) :=
    (alteredSame c s 52 4 .x14 delay .x16 (by decide) (by decide) (by decide)).trans sum
  have sumWithDelay : delaySum c = smoothSum c + delay := by unfold delaySum; rw [if_pos app]
  have add : FetchedFull c.p.base q56 [pureEvent c 56] q60 := by
    apply straightBase c q56 56 (.RTYPE (r 14, r 16, r 13, .ADD)) .x13 (delaySum c) (by decide)
      at56 (by decide) (by decide) (by decide) (decode56 q56 (landingDisabled c at56.frame))
      (traceSkip c q56 56 at56.pc (by decide))
    let a := stage c q56 56 4
    have left := readReg16 a _ (stageRead (by decide) old16)
    have right := readReg14 a _ (stageRead (by decide) (alteredOwn c s 52 4 .x14 delay (by decide)))
    change (execute_RTYPE (r 14) (r 16) (r 13) .ADD).run a = _
    simp only [execute_RTYPE, run_bind, run_pure, left, right, sumWithDelay]
    rfl
  let take := decide ((delaySum c).toNat < (smoothSum c).toNat)
  let t := branched c q60 60 96 4 take
  have at13 := alteredOwn c q56 56 4 .x13 (delaySum c) (by decide)
  have at16 := (alteredSame c q56 56 4 .x13 (delaySum c) .x16 (by decide) (by decide) (by decide)).trans old16
  have tail : FetchedFull c.p.base q60 [pureEvent c 60] t :=
    branchBase c q60 60 96 36 .BLTU (r 13) (r 16) (delaySum c) (smoothSum c) take at60
      (by decide) (by decide) (by decide) (decode60 q60 (landingDisabled c at60.frame)) (by decide) (by decide)
      (branchOffset c 60 36 36 rfl) (by simp) rfl
      (readReg13 _ _ (stageRead (by decide) at13)) (readReg16 _ _ (stageRead (by decide) at16))
  have index : (if take then 96 else 60+4) = (if (delaySum c).toNat < (smoothSum c).toNat then 96 else 64) := by
    unfold take
    by_cases b : (delaySum c).toNat < (smoothSum c).toNat <;> simp [b]
  refine ⟨t, join read (join add tail), index ▸ branchedReady at60 96 4 take, ?_, ?_⟩
  · exact (branchedSame c q60 60 96 4 take .x13 (by decide) (by decide)).trans at13
  · exact (branchedSame c q60 60 96 4 take .x15 (by decide) (by decide)).trans
      ((alteredSame c q56 56 4 .x13 _ .x15 (by decide) (by decide) (by decide)).trans
        ((alteredSame c s 52 4 .x14 delay .x15 (by decide) (by decide) (by decide)).trans bias))

private theorem handoffDelay (c : FullContext) (s : RAMMachine) (h : Ready c s 64)
    (sum : s.regs.get? .x13 = some (delaySum c)) (bias : s.regs.get? .x15 = some (c.p.conn + 2047)) :
    ∃ t, FetchedFull c.p.base s [pureEvent c 64] t ∧ Ready c t 66 ∧
      t.regs.get? .x16 = some (delaySum c) ∧ t.regs.get? .x15 = some (c.p.conn + 2047) := by
  let t := altered c s 64 2 .x16 (delaySum c)
  refine ⟨t, ?_, alteredReady h 2 .x16 _ (by simp [ScratchRegister]) (by simp [Preserved]) (by decide),
    alteredOwn c s 64 2 .x16 _ (by decide), ?_⟩
  · apply straightCompressed c s 64 (.C_MV (r 16, r 13)) .x16 (delaySum c) (by decide) h
      (by decide) (by decide) (decode64 s (zca_of_frame h.frame c.misa))
      (traceSkip c s 64 h.pc (by decide))
    let a := stage c s 64 2
    have source := readReg13 a _ (stageRead (by decide) sum)
    change (execute_RTYPE (r 13) (r 0) (r 16) .ADD).run a = _
    simp only [execute_RTYPE, run_bind, run_pure, readZero, source]
    have move : (0 : Word) + delaySum c = delaySum c := BitVec.zero_add _
    rw [move]
    rfl
  · exact (alteredSame c s 64 2 .x16 _ .x15 (by decide) (by decide) (by decide)).trans bias


private theorem clampBackoff (c : FullContext) (s : RAMMachine) (h : Ready c s 66)
    (sum : s.regs.get? .x16 = some (delaySum c)) (bias : s.regs.get? .x15 = some (c.p.conn + 2047)) :
    ∃ t, FetchedFull c.p.base s (clampTrace c) t ∧ Ready c t 78 ∧
      t.regs.get? .x16 = some (delaySum c) ∧
      t.regs.get? .x14 = some (BitVec.ofNat 64 (backoff (inputs c.toContext).count)) := by
  let count := (inputs c.toContext).count
  let q70 := altered c s 66 4 .x14 count
  let q72 := altered c q70 70 2 .x13 16
  have at70 : Ready c q70 70 :=
    alteredReady h 4 .x14 count (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have at72 : Ready c q72 72 :=
    alteredReady at70 2 .x13 16 (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have ea := connOffset c.p.conn 249 countOffset rfl
  have read : FetchedFull c.p.base s [(relativeAddress c.p.base 66, some (c.p.conn + countOffset, 8), none)] q70 :=
    readConnAt c s 66 249 countOffset count h (by decide) (by decide) (by decide)
      (decode66 s (landingDisabled c h.frame)) bias (readAtConn c s 66 countOffset 249 h bias ea (by simp))
      (by decide) (by decide) ea rfl
  have limit : FetchedFull c.p.base q70 [pureEvent c 70] q72 := by
    apply straightCompressed c q70 70 (.C_LI (16, r 13)) .x13 16 (by decide) at70 (by decide) (by decide)
      (decode70 q70 (zca_of_frame at70.frame c.misa)) (traceSkip c q70 70 at70.pc (by decide))
    rfl
  have sum72 : q72.regs.get? .x16 = some (delaySum c) :=
    (alteredSame c q70 70 2 .x13 16 .x16 (by decide) (by decide) (by decide)).trans
      ((alteredSame c s 66 4 .x14 count .x16 (by decide) (by decide) (by decide)).trans sum)
  have count72 : q72.regs.get? .x14 = some count :=
    (alteredSame c q70 70 2 .x13 16 .x14 (by decide) (by decide) (by decide)).trans
      (alteredOwn c s 66 4 .x14 count (by decide))
  have limit72 := alteredOwn c q70 70 2 .x13 (16 : Word) (by decide)
  have branch (take : Bool) (test : branchCond 16 count .BGEU = take) :
      FetchedFull c.p.base q72 [pureEvent c 72] (branched c q72 72 78 4 take) :=
    branchBase c q72 72 78 6 .BGEU (r 13) (r 14) 16 count take at72
      (by decide) (by decide) (by decide) (decode72 q72 (landingDisabled c at72.frame))
      (by decide) (by decide) (branchOffset c 72 6 6 rfl) (by simp) test
      (readReg13 _ _ (stageRead (by decide) limit72)) (readReg14 _ _ (stageRead (by decide) count72))
  by_cases large : 16 < (inputs c.toContext).count.toNat
  · have test : branchCond 16 count .BGEU = false := by
      change decide (count.toNat ≤ 16) = false
      exact decide_eq_false (by change 16 < count.toNat at large; omega)
    let q76 := branched c q72 72 78 4 false
    let t := altered c q76 76 2 .x14 16
    have at76 : Ready c q76 76 := branchedReady at72 78 4 false
    have at78 : Ready c t 78 :=
      alteredReady at76 2 .x14 16 (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
    have move : FetchedFull c.p.base q76 [pureEvent c 76] t := by
      apply straightCompressed c q76 76 (.C_MV (r 14, r 13)) .x14 16 (by decide) at76
        (by decide) (by decide) (decode76 q76 (zca_of_frame at76.frame c.misa))
        (traceSkip c q76 76 at76.pc (by decide))
      let a := stage c q76 76 2
      have source := readReg13 a _ (stageRead (by decide)
        ((branchedSame c q72 72 78 4 false .x13 (by decide) (by decide)).trans limit72))
      change (execute_RTYPE (r 13) (r 0) (r 14) .ADD).run a = _
      simp only [execute_RTYPE, run_bind, run_pure, readZero, source]
      rfl
    refine ⟨t, ?_, at78, ?_, ?_⟩
    · simpa only [clampTrace, if_pos large] using join read (join limit (join (branch false test) move))
    · exact (alteredSame c q76 76 2 .x14 16 .x16 (by decide) (by decide) (by decide)).trans
        ((branchedSame c q72 72 78 4 false .x16 (by decide) (by decide)).trans sum72)
    · have capped : backoff (inputs c.toContext).count = 16 := by
        unfold backoff maxBackoff
        apply Nat.min_eq_right
        omega
      rw [capped]
      exact alteredOwn c q76 76 2 .x14 16 (by decide)
  · have le : count.toNat ≤ 16 := by change ¬ 16 < count.toNat at large; omega
    have test : branchCond 16 count .BGEU = true := by
      change decide (count.toNat ≤ 16) = true
      exact decide_eq_true le
    let t := branched c q72 72 78 4 true
    refine ⟨t, ?_, branchedReady at72 78 4 true, ?_, ?_⟩
    · simpa only [clampTrace, if_neg large] using join read (join limit (branch true test))
    · exact (branchedSame c q72 72 78 4 true .x16 (by decide) (by decide)).trans sum72
    · have capped : backoff (inputs c.toContext).count = count.toNat := Nat.min_eq_left le
      rw [capped, BitVec.ofNat_toNat]
      exact (branchedSame c q72 72 78 4 true .x14 (by decide) (by decide)).trans count72

private theorem shiftCount (k : Nat) (bound : k < 64) :
    (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) 5 0).toNat = k := by
  change ((BitVec.ofNat 64 k).extractLsb' 0 6).toNat = k
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega



private theorem finishShift (c : FullContext) (s : RAMMachine) (h : Ready c s 78)
    (sum : s.regs.get? .x16 = some (delaySum c))
    (count : s.regs.get? .x14 = some (BitVec.ofNat 64 (backoff (inputs c.toContext).count))) :
    ∃ t, FetchedFull c.p.base s (shiftTrace c) t ∧
      Ready c t (if outputPeriod c >>> backoff (inputs c.toContext).count ≠ delaySum c then 96 else 90) ∧
      t.regs.get? .x13 = some (outputPeriod c) := by
  let total := delaySum c
  let n := backoff (inputs c.toContext).count
  let shifted := outputPeriod c
  let roundtrip := shifted >>> n
  have bound : n < 64 := by unfold n backoff maxBackoff; omega
  let q82 := altered c s 78 4 .x13 shifted
  let q86 := altered c q82 82 4 .x14 roundtrip
  have at82 : Ready c q82 82 :=
    alteredReady h 4 .x13 shifted (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have at86 : Ready c q86 86 :=
    alteredReady at82 4 .x14 roundtrip (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)
  have left : FetchedFull c.p.base s [pureEvent c 78] q82 := by
    apply straightBase c s 78 (.RTYPE (r 14, r 16, r 13, .SLL)) .x13 shifted (by decide)
      h (by decide) (by decide) (by decide) (decode78 s (landingDisabled c h.frame))
      (traceSkip c s 78 h.pc (by decide))
    let a := stage c s 78 4
    have data := readReg16 a _ (stageRead (by decide) sum)
    have shift := readReg14 a _ (stageRead (by decide) count)
    change (execute_RTYPE (r 14) (r 16) (r 13) .SLL).run a = _
    simp only [execute_RTYPE, run_bind, run_pure, data, shift]
    rw [show Sail.shift_bits_left total
        (Sail.BitVec.extractLsb (BitVec.ofNat 64 n) ((Functions.log2_xlen : Int) - 1).toNat 0) = shifted by
      change total <<< (Sail.BitVec.extractLsb (BitVec.ofNat 64 n) 5 0).toNat = _
      rw [shiftCount n bound]
      rfl]
    rfl
  have right : FetchedFull c.p.base q82 [pureEvent c 82] q86 := by
    apply straightBase c q82 82 (.RTYPE (r 14, r 13, r 14, .SRL)) .x14 roundtrip (by decide)
      at82 (by decide) (by decide) (by decide) (decode82 q82 (landingDisabled c at82.frame))
      (traceSkip c q82 82 at82.pc (by decide))
    let a := stage c q82 82 4
    have data := readReg13 a _ (stageRead (by decide) (alteredOwn c s 78 4 .x13 shifted (by decide)))
    have at14 := (alteredSame c s 78 4 .x13 shifted .x14 (by decide) (by decide) (by decide)).trans count
    have shift := readReg14 a _ (stageRead (by decide) at14)
    change (execute_RTYPE (r 14) (r 13) (r 14) .SRL).run a = _
    simp only [execute_RTYPE, run_bind, run_pure, data, shift]
    rw [show Sail.shift_bits_right shifted
        (Sail.BitVec.extractLsb (BitVec.ofNat 64 n) ((Functions.log2_xlen : Int) - 1).toNat 0) = roundtrip by
      change shifted >>> (Sail.BitVec.extractLsb (BitVec.ofNat 64 n) 5 0).toNat = _
      rw [shiftCount n bound]]
    rfl
  let take := decide (roundtrip ≠ total)
  let t := branched c q86 86 96 4 take
  have test : branchCond roundtrip total .BNE = take := by
    change (!(roundtrip == total)) = decide (roundtrip ≠ total)
    by_cases eq : roundtrip = total
    · simp [eq]
    · rw [beq_eq_false_iff_ne.mpr eq, decide_eq_true eq]
      rfl
  have value := (alteredSame c q82 82 4 .x14 roundtrip .x13 (by decide) (by decide) (by decide)).trans
    (alteredOwn c s 78 4 .x13 shifted (by decide))
  have keepSum := (alteredSame c q82 82 4 .x14 roundtrip .x16 (by decide) (by decide) (by decide)).trans
    ((alteredSame c s 78 4 .x13 shifted .x16 (by decide) (by decide) (by decide)).trans sum)
  have tail : FetchedFull c.p.base q86 [pureEvent c 86] t :=
    branchBase c q86 86 96 10 .BNE (r 14) (r 16) roundtrip total take at86
      (by decide) (by decide) (by decide) (decode86 q86 (landingDisabled c at86.frame))
      (by decide) (by decide) (branchOffset c 86 10 10 rfl) (by simp) test
      (readReg14 _ _ (stageRead (by decide) (alteredOwn c q82 82 4 .x14 roundtrip (by decide))))
      (readReg16 _ _ (stageRead (by decide) keepSum))
  have index : (if take then 96 else 86 + 4) =
      (if outputPeriod c >>> backoff (inputs c.toContext).count ≠ delaySum c then 96 else 90) := by
    change (if decide (roundtrip ≠ total) then 96 else 86 + 4) = (if roundtrip ≠ total then 96 else 90)
    by_cases eq : roundtrip = total <;> simp [eq]
  exact ⟨t, join left (join right tail), index ▸ branchedReady at86 96 4 take,
    (branchedSame c q86 86 96 4 take .x13 (by decide) (by decide)).trans value⟩

private theorem patchRegs (s : RAMMachine) (ptr value : Address) :
    (patchWord s ptr value).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

private theorem patchMemCongr {s t : RAMMachine} (ptr value : Address) (same : s.mem = t.mem) :
    (patchWord s ptr value).mem = (patchWord t ptr value).mem := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, same]

private theorem readReg12 (s : RAMMachine) (a : Word) (h : s.regs.get? .x12 = some a) :
    (rX_bits (r 12)).run s = .ok a s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 _ h]

private theorem executeStore (s t : RAMMachine) (data : Word)
    (read : (rX_bits (r 13)).run s = .ok data s)
    (write : (vmem_write (r 12) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 13) (r 12) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    exact BitVec.setWidth_eq _
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

private theorem writeMapped (c : FullContext) (o : OutputRAM c) (s : RAMMachine) (frame : ProtectedFrame c.footprint c.p.entry s)
    (p : s.regs.get? .x12 = some c.p.outPtr) (value : Word) (data : (rX_bits (r 13)).run s = .ok value s) :
    (execute_STORE 0 (r 13) (r 12) 8).run s =
      .ok (.Retire_Success ()) (patchWord s o.physical value) := by
  have rp := readReg12 s _ p
  have lease := o.platform.transport c.p.entry s _ _ frame o.writable
  have unm := lease.unmasked
  have writes := virtualWordWrite lease c.outputExtent.1 value
  have access : (vmem_write (r 12) 0 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s o.physical value) := by
    change (rX_bits (.Regidx 12#5)).run s = .ok c.p.outPtr s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact executeStore s _ value data access


private theorem successAt (c : FullContext) (o : OutputRAM c) (s : RAMMachine)
    (h : Ready c s 90) (v : s.regs.get? .x13 = some (outputPeriod c))
    (ref : result (inputs c.toContext) = (0, some (outputPeriod c))) :
    ∃ t, FetchedFull c.p.base s (successTrace c) t ∧
      t.mem = (patchWord c.p.entry o.physical (outputPeriod c)).mem ∧ FullReturn c t := by
  let a := stage c s 90 2
  let p := patchWord a o.physical (outputPeriod c)
  let q92 := nextAt c p 92
  have outReg : s.regs.get? .x12 = some c.p.outPtr := (h.regs .x12 (by simp [Preserved])).trans c.output
  have effect : (executeFull (.C_SD (0, cr 4, cr 5))).run a = .ok (.Retire_Success ()) p :=
    writeMapped c o a (readyStage c h 2).frame (stageRead (by decide) outReg)
      (outputPeriod c) (readReg13 a _ (stageRead (by decide) v))
  have next : p.regs.get? .nextPC = some (relativeAddress c.p.base 92) := by
    unfold p
    rw [patchRegs]
    exact nextStraight c s 90 2
  have event : observeFull c.p.base s = some (relativeAddress c.p.base 90, none, some (c.p.outPtr, 8)) := by
    simp only [observeFull, h.pc, bind, Option.bind, relativeDelta]
    change (do let b ← s.regs.get? .x12; pure (_, none, some (b, 8))) = _
    rw [outReg]
    rfl
  have store : FetchedFull c.p.base s [(relativeAddress c.p.base 90, none, some (c.p.outPtr, 8))] q92 :=
    replayCompressed c s p 90 92 _ h (by decide) (by decide) (decode90 s (zca_of_frame h.frame c.misa))
      event effect next
  have patchedFrame := frame_trans (readyStage c h 2).frame (frame_patchWord c.footprint a o.physical (outputPeriod c) o.separated)
  have frame92 : ProtectedFrame c.footprint c.p.entry q92 :=
    frameSet c patchedFrame .PC _ (by simp [ScratchRegister])
  have pc92 : q92.regs.get? .PC = some (relativeAddress c.p.base 92) := read_put _ _ _
  have code92 := fetchAt c 92 (by decide) frame92 pc92
  have fetch92 : (fetch ()).run q92 = .ok (.F_RVC 0x4501) q92 := by rw [code92]; rfl
  let b := stage c q92 92 2
  let u := put b .x10 0
  let q94 := nextAt c u 94
  have setStatus : (executeFull (.C_LI (0, r 10))).run b = .ok (.Retire_Success ()) u := rfl
  have next92 : u.regs.get? .nextPC = some (relativeAddress c.p.base 94) := by
    change (put b .x10 0).regs.get? .nextPC = _
    rw [read_put_other _ _ _ _ (by decide : Register.nextPC ≠ Register.x10)]
    exact nextStraight c q92 92 2
  have set : FetchedFull c.p.base q92 [pureEvent c 92] q94 :=
    .next (traceSkip c q92 92 pc92 (by decide))
      (retire_compressed executeFull _ _ _ _ pc92 fetch92 (decode92 q92 (zca_of_frame frame92 c.misa))
        setStatus next92) (.done q94)
  have frameB := frameSet c frame92 .nextPC (relativeAddress c.p.base 92 + 2#64) (by simp [ScratchRegister])
  have frameU := frameSet c frameB .x10 0 (by simp [ScratchRegister])
  have frame94 : ProtectedFrame c.footprint c.p.entry q94 :=
    frameSet c frameU .PC _ (by simp [ScratchRegister])
  have pc94 : q94.regs.get? .PC = some (relativeAddress c.p.base 94) := read_put _ _ _
  have regs94 (reg : Register) (same : Preserved reg) :
      q94.regs.get? reg = c.p.entry.regs.get? reg := by
    simp only [q94, u, b, q92, p, a, stage, nextAt, read_put_other _ .PC reg _ same.1,
      read_put_other _ .nextPC reg _ same.2.1, read_put_other _ .x10 reg _ same.2.2.1, patchRegs]
    exact h.regs reg same
  have status : q94.regs.get? .x10 = some (result (inputs c.toContext)).1 := by
    rw [ref]
    exact (read_put_other _ .PC .x10 _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t, tail, mem, norm⟩ := returnAt c q94 94 frame94 pc94 regs94 (by decide) (by decide)
    (decode94 q94 (zca_of_frame frame94 c.misa)) (by decide) status
  refine ⟨t, join store (join set tail), mem.trans ?_, norm⟩
  change p.mem = _
  exact patchMemCongr o.physical (outputPeriod c) h.mem

private theorem referenceEquation (c : FullContext) :
    result (inputs c.toContext) =
      if 2 < (inputs c.toContext).space.toNat ∨ (inputs c.toContext).variance >>> (62 : Nat) ≠ 0 then
        (2, none)
      else if (smoothSum c).toNat < (basePeriod (inputs c.toContext).variance).toNat ∨
        (delaySum c).toNat < (smoothSum c).toNat ∨
        outputPeriod c >>> backoff (inputs c.toContext).count ≠ delaySum c then (2, none)
      else (0, some (outputPeriod c)) := (checkedPeriod_eq _).symm

private theorem traceBound (c : FullContext) : (remainingTrace c).length ≤ 30 := by
  unfold remainingTrace
  unfold floorTrace
  split
  all_goals
    split
    · simp [firstTrace, smoothTrace, failTrace]
    split
    · simp [firstTrace, smoothTrace, routeTrace, delayTrace, failTrace]
    unfold clampTrace
    split <;> split <;> split <;>
      simp [firstTrace, smoothTrace, routeTrace, delayTrace, shiftTrace, successTrace, failTrace]

private theorem reachClamp (c : FullContext) (q : RAMMachine) (h : Ready c q 42)
    (sum : q.regs.get? .x16 = some (smoothSum c))
    (v : q.regs.get? .x13 = some (basePeriod (inputs c.toContext).variance))
    (space : q.regs.get? .x11 = some (inputs c.toContext).space)
    (bias : q.regs.get? .x15 = some (c.p.conn + 2047))
    (smoothFits : ¬ (smoothSum c).toNat < (basePeriod (inputs c.toContext).variance).toNat)
    (delayFits : ¬ (delaySum c).toNat < (smoothSum c).toNat) :
    ∃ t, FetchedFull c.p.base q (routeTrace c ++
      (if (inputs c.toContext).space = 2 then delayTrace c ++ [pureEvent c 64] else [])) t ∧
      Ready c t 66 ∧ t.regs.get? .x16 = some (delaySum c) ∧ t.regs.get? .x15 = some (c.p.conn + 2047) := by
  obtain ⟨a, start, ready, sumA, biasA⟩ := routeDelay c q h sum v space bias smoothFits
  by_cases app : (inputs c.toContext).space = 2
  · rw [if_pos app] at ready
    obtain ⟨b, mid, readyB, sumB, biasB⟩ := addDelay c a ready app sumA biasA
    rw [if_neg delayFits] at readyB
    obtain ⟨t, tail, readyT, sumT, biasT⟩ := handoffDelay c b readyB sumB biasB
    exact ⟨t, by simpa only [if_pos app] using join start (join mid tail), readyT, sumT, biasT⟩
  · rw [if_neg app] at ready
    have same : delaySum c = smoothSum c := by
      unfold delaySum
      rw [if_neg app]
      change smoothSum c + 0#64 = _
      rw [BitVec.add_zero]
    exact ⟨a, by simpa only [if_neg app, List.append_nil] using start, ready, same ▸ sumA, biasA⟩

theorem remaining_equal : ExpectedRemaining := by
  intro c o valid varFits
  have firstGuard : ¬ (2 < (inputs c.toContext).space.toNat ∨ (inputs c.toContext).variance >>> (62 : Nat) ≠ 0) :=
    not_or.mpr ⟨by omega, Classical.not_not.mpr varFits⟩
  have bound := traceBound c
  obtain ⟨q, start, ready, sum, v, space, bias⟩ := reachSmoothTest c valid varFits
  by_cases smoothFail : (smoothSum c).toNat < (basePeriod (inputs c.toContext).variance).toNat
  · let u := branched c q 42 96 4 true
    have middle : FetchedFull c.p.base q [pureEvent c 42] u := by
      simpa only [decide_eq_true smoothFail] using smoothDecision c q ready sum v
    have outcome : result (inputs c.toContext) = (2, none) := by
      rw [referenceEquation, if_neg firstGuard, if_pos (Or.inl smoothFail)]
    obtain ⟨t, tail, mem, norm⟩ := failAt c u (branchedReady ready 96 4 true) outcome
    refine ⟨t, ?_, ?_, norm, bound⟩
    · simpa only [remainingTrace, if_pos smoothFail, List.append_assoc] using join start (join middle tail)
    · simpa only [storeReference, outcome] using mem
  · by_cases delayFail : (delaySum c).toNat < (smoothSum c).toNat
    · have app : (inputs c.toContext).space = 2 := by
        apply Classical.byContradiction
        intro notApp
        unfold delaySum at delayFail
        rw [if_neg notApp] at delayFail
        change (smoothSum c + 0#64).toNat < (smoothSum c).toNat at delayFail
        rw [BitVec.add_zero] at delayFail
        omega
      obtain ⟨a, routed, readyA, sumA, biasA⟩ := routeDelay c q ready sum v space bias smoothFail
      rw [if_pos app] at readyA
      obtain ⟨u, delayed, readyU, _, _⟩ := addDelay c a readyA app sumA biasA
      rw [if_pos delayFail] at readyU
      have outcome : result (inputs c.toContext) = (2, none) := by
        rw [referenceEquation, if_neg firstGuard, if_pos (Or.inr (Or.inl delayFail))]
      obtain ⟨t, tail, mem, norm⟩ := failAt c u readyU outcome
      refine ⟨t, ?_, ?_, norm, bound⟩
      · simpa only [remainingTrace, if_neg smoothFail, if_pos delayFail, List.append_assoc] using
          join start (join routed (join delayed tail))
      · simpa only [storeReference, outcome] using mem
    · obtain ⟨a, routed, readyA, sumA, biasA⟩ := reachClamp c q ready sum v space bias smoothFail delayFail
      obtain ⟨b, clamped, readyB, sumB, count⟩ := clampBackoff c a readyA sumA biasA
      obtain ⟨u, shifted, readyU, value⟩ := finishShift c b readyB sumB count
      by_cases shiftFail : outputPeriod c >>> backoff (inputs c.toContext).count ≠ delaySum c
      · rw [if_pos shiftFail] at readyU
        have outcome : result (inputs c.toContext) = (2, none) := by
          rw [referenceEquation, if_neg firstGuard, if_pos (Or.inr (Or.inr shiftFail))]
        obtain ⟨t, tail, mem, norm⟩ := failAt c u readyU outcome
        refine ⟨t, ?_, ?_, norm, bound⟩
        · simpa only [remainingTrace, if_neg smoothFail, if_neg delayFail, if_pos shiftFail, List.append_assoc] using
            join start (join routed (join clamped (join shifted tail)))
        · simpa only [storeReference, outcome] using mem
      · rw [if_neg shiftFail] at readyU
        have outcome : result (inputs c.toContext) = (0, some (outputPeriod c)) := by
          rw [referenceEquation, if_neg firstGuard, if_neg (not_or.mpr ⟨smoothFail, not_or.mpr ⟨delayFail, shiftFail⟩⟩)]
        obtain ⟨t, tail, mem, norm⟩ := successAt c o u readyU value outcome
        refine ⟨t, ?_, ?_, norm, bound⟩
        · simpa only [remainingTrace, if_neg smoothFail, if_neg delayFail, if_neg shiftFail, List.append_assoc] using
            join start (join routed (join clamped (join shifted tail)))
        · simpa only [storeReference, outcome] using mem

#print axioms remaining_equal

end Quic.PTOPeriod.RISCV64

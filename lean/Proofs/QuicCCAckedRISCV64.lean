import Models.RISCV64Dispatch
import Requirements.QuicCCAckedRISCV64
import Proofs.QuicCCAckedDivision
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.CCAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private def instructionAt : Nat → instruction
  | 0 => .LOAD (0, r 11, r 11, false, 8)
  | 4 => .LOAD (16, r 10, r 13, false, 8)
  | 8 => .BTYPE (96, r 11, r 13, .BGEU)
  | 12 => .LOAD (0, r 12, r 12, false, 8)
  | 16 => .LOAD (0, r 10, r 13, false, 8)
  | 20 => .LOAD (8, r 10, r 14, false, 8)
  | 24 => .BTYPE (68, r 14, r 13, .BLTU)
  | 28 => .BTYPE (84, r 0, r 13, .BEQ)
  | 32 => .ITYPE (1200, r 0, r 14, .ADDI)
  | 36 => .MUL (r 14, r 12, r 15, ⟨.High, .Unsigned, .Unsigned⟩)
  | 40 => .BTYPE (72, r 0, r 15, .BNE)
  | 44 => .MUL (r 14, r 12, r 12, ⟨.Low, .Signed, .Signed⟩)
  | 48 => .ITYPE (64, r 0, r 14, .ADDI)
  | 52 => .ITYPE (0, r 0, r 15, .ADDI)
  | 56 => .ITYPE (4095, r 14, r 14, .ADDI)
  | 60 => .SHIFTIOP (1, r 15, r 15, .SLLI)
  | 64 => .RTYPE (r 14, r 12, r 16, .SRL)
  | 68 => .BTYPE (16, r 13, r 16, .BLTU)
  | 72 => .RTYPE (r 14, r 13, r 16, .SLL)
  | 76 => .RTYPE (r 16, r 12, r 12, .SUB)
  | 80 => .ITYPE (1, r 15, r 15, .ADDI)
  | 84 => .BTYPE (8164, r 0, r 14, .BNE)
  | 88 => .ITYPE (0, r 15, r 12, .ADDI)
  | 92 => .RTYPE (r 12, r 13, r 12, .ADD)
  | 96 => .BTYPE (16, r 13, r 12, .BLTU)
  | 100 => .STORE (0, r 12, r 10, 8)
  | 104 => .ITYPE (0, r 0, r 10, .ADDI)
  | 108 => .JALR (0, r 1, r 0)
  | 112 => .ITYPE (2, r 0, r 10, .ADDI)
  | 116 => .JALR (0, r 1, r 0)
  | _ => .ILLEGAL 0

private theorem siteCases (i : Nat) (hi : i ∈ offsets) :
    i = 0 ∨
      i = 4 ∨
      i = 8 ∨
      i = 12 ∨
      i = 16 ∨
      i = 20 ∨
      i = 24 ∨
      i = 28 ∨
      i = 32 ∨
      i = 36 ∨
      i = 40 ∨
      i = 44 ∨
      i = 48 ∨
      i = 52 ∨
      i = 56 ∨
      i = 60 ∨
      i = 64 ∨
      i = 68 ∨
      i = 72 ∨
      i = 76 ∨
      i = 80 ∨
      i = 84 ∨
      i = 88 ∨
      i = 92 ∨
      i = 96 ∨
      i = 100 ∨
      i = 104 ∨
      i = 108 ∨
      i = 112 ∨
      i = 116 := by
  obtain ⟨j, hj, h⟩ := List.mem_map.mp hi
  have bound := List.mem_range.mp hj
  omega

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

private theorem decodeAt (s : RAMMachine) (i : Nat) (hi : i ∈ offsets)
    (disabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s)
    (misa : s.regs.get? .misa = some 0x800000000014112d#64) :
    (encdec_backwards (halfword (i + 2) ++ halfword i)).run s =
      .ok (instructionAt i) s := by
  obtain ⟨mul, mulSubset⟩ := executableFeatures s misa
  rcases siteCases i hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    change (encdec_backwards _).run s = .ok _ s
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, disabled, mul, mulSubset, ↓reduceIte]
    first
    | rfl
    | rw [decodeMul s _ (by decide +kernel)]
      simp only [mul, mulSubset, Bool.or_true, if_true]
      rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem fetchAt (c : Context) {s : RAMMachine} (i : Nat) (hi : i ∈ offsets)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base i)) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base (highHalf c.map c.p.base i ++ halfword i)) s := by
  exact fetch_from_mapping _ _ _ pc (c.codeAligned i hi) (zca_of_frame frame c.misa)
    (initialFetchGranules_to_fetchGranules (c.fetch s frame i hi))

private theorem landingDisabled (c : Context) {s : RAMMachine}
    (frame : ProtectedFrame c.footprint c.p.entry s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame frame c.misa c.supervisor c.machine c.privilege

private theorem alignedOffset (pointer : Address) (a : Nat) (p : pointer.toNat % 8 = 0)
    (off : a % 8 = 0) : (pointer + BitVec.ofNat 64 a).toNat % 8 = 0 := by
  simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide, Nat.add_mod, p, off]

private theorem readMapped (c : Context) {s : RAMMachine} (reg : regidx)
    (pointer immediate a : Address) (address : pointer + immediate = a)
    (which : ReadAddress c.p a)
    (aligned : a.toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.p.entry s)
    (memory : s.mem = c.p.entry.mem)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map a 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, modeRun⟩ := c.mode s frame.1
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have grant := c.load s frame a which (fun _ _ => by rw [memory])
  have ram : OrdinaryRead c.map s a 8 (.Load .Data) :=
    ⟨c.physicalRead a, grant.translated, grant.data⟩
  have unm := grant.unmasked
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user modeRun ram aligned
  rwa [address] at read

private theorem patchRegs (s : RAMMachine) (ptr value : Address) :
    (patchWord s ptr value).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

private theorem patchMemCongr {s t : RAMMachine} (ptr value : Address) (same : s.mem = t.mem) :
    (patchWord s ptr value).mem = (patchWord t ptr value).mem := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, same]

private theorem relativeDelta (base : Address) (n : Nat) :
    ((relativeAddress base n) - base).toNat = n % 2^64 := by
  rw [relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
  exact BitVec.toNat_ofNat _ _

private theorem relativeAdvance (base : Address) (n m : Nat) :
    relativeAddress base n + BitVec.ofNat 64 m = relativeAddress base (n+m) := by
  simp [relativeAddress, BitVec.add_assoc, BitVec.ofNat_add]

private theorem frameSet (c : Context) {s : RAMMachine}
    (h : ProtectedFrame c.footprint c.p.entry s)
    (reg : Register) (value : RegisterType reg) (scratch : ScratchRegister reg) :
    ProtectedFrame c.footprint c.p.entry (put s reg value) :=
  frame_trans h (frame_put _ _ _ _ scratch)


private def Kept (reg : Register) : Prop :=
  reg ≠ .PC ∧ reg ≠ .nextPC ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧
    reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 ∧ reg ≠ .x16

private def Frame (c : Context) (s : RAMMachine) : Prop :=
  ProtectedFrame c.footprint c.p.entry s ∧
    ∀ reg, Kept reg → s.regs.get? reg = c.p.entry.regs.get? reg

private theorem initialFrame (c : Context) : Frame c c.p.entry :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private theorem frameWrite {c : Context} {s : RAMMachine} (h : Frame c s)
    (reg : Register) (notKept : ¬ Kept reg) (scratch : ScratchRegister reg) (v : RegisterType reg) :
    Frame c (put s reg v) := by
  refine ⟨frameSet c h.1 reg v scratch, ?_⟩
  intro q qKept
  have neq : q ≠ reg := fun same => notKept (same ▸ qKept)
  rw [read_put_other _ _ _ _ neq]
  exact h.2 _ qKept

private def stage (c : Context) (off : Nat) (s : RAMMachine) : RAMMachine :=
  put s .nextPC (relativeAddress c.p.base off + 4#64)

private def straight (c : Context) (off : Nat) (s : RAMMachine) (reg : Register)
    (v : RegisterType reg) : RAMMachine :=
  put (put (stage c off s) reg v) .PC (relativeAddress c.p.base (off + 4))

private def jumped (c : Context) (off dest : Nat) (s : RAMMachine) : RAMMachine :=
  put (put (stage c off s) .nextPC (relativeAddress c.p.base dest)) .PC
    (relativeAddress c.p.base dest)

private def fellThrough (c : Context) (off : Nat) (s : RAMMachine) : RAMMachine :=
  put (stage c off s) .PC (relativeAddress c.p.base (off + 4))

private theorem stageFrame {c : Context} {s : RAMMachine} (f : Frame c s) (off : Nat) :
    Frame c (stage c off s) := frameWrite f .nextPC (by simp [Kept]) (by simp [ScratchRegister]) _

private theorem straightFrame {c : Context} {s : RAMMachine} (f : Frame c s) (off : Nat)
    (reg : Register) (v : RegisterType reg) (scratch : ScratchRegister reg) (notKept : ¬ Kept reg) :
    Frame c (straight c off s reg v) :=
  frameWrite (frameWrite (stageFrame f off) reg notKept scratch v) .PC
    (by simp [Kept]) (by simp [ScratchRegister]) _

private theorem jumpFrame {c : Context} {s : RAMMachine} (f : Frame c s) (off dest : Nat) :
    Frame c (jumped c off dest s) :=
  frameWrite (frameWrite (stageFrame f off) .nextPC (by simp [Kept]) (by simp [ScratchRegister]) _)
    .PC (by simp [Kept]) (by simp [ScratchRegister]) _

private theorem fallFrame {c : Context} {s : RAMMachine} (f : Frame c s) (off : Nat) :
    Frame c (fellThrough c off s) :=
  frameWrite (stageFrame f off) .PC (by simp [Kept]) (by simp [ScratchRegister]) _

private theorem straightPC (c : Context) (s : RAMMachine) (off : Nat) (reg : Register)
    (v : RegisterType reg) :
    (straight c off s reg v).regs.get? .PC = some (relativeAddress c.p.base (off + 4)) :=
  read_put _ _ _

private theorem straightSame (c : Context) (s : RAMMachine) (off : Nat)
    (reg : Register) (v : RegisterType reg) (read : Register)
    (hp : read ≠ .PC) (hn : read ≠ .nextPC) (hr : read ≠ reg) :
    (straight c off s reg v).regs.get? read = s.regs.get? read := by
  simp only [straight, stage, read_put_other _ _ _ _ hp, read_put_other _ _ _ _ hn,
    read_put_other _ _ _ _ hr]

private theorem straightOwn (c : Context) (s : RAMMachine) (off : Nat)
    (reg : Register) (v : RegisterType reg) (hp : reg ≠ .PC) :
    (straight c off s reg v).regs.get? reg = some v := by
  simp only [straight, read_put_other _ _ _ _ hp, read_put]

private theorem stageSame (c : Context) (s : RAMMachine) (off : Nat) (reg : Register)
    (hn : reg ≠ .nextPC) : (stage c off s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ hn

private theorem branchSame (c : Context) (s : RAMMachine) (off dest : Nat) (reg : Register)
    (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) (take : Prop) [Decidable take] :
    (if take then jumped c off dest s else fellThrough c off s).regs.get? reg = s.regs.get? reg := by
  split <;> simp only [jumped, fellThrough, stage, read_put_other _ _ _ _ hp, read_put_other _ _ _ _ hn]

private theorem branchFrame (c : Context) (s : RAMMachine) (off dest : Nat)
    (f : Frame c s) (take : Prop) [Decidable take] :
    Frame c (if take then jumped c off dest s else fellThrough c off s) := by
  split
  · exact jumpFrame f off dest
  · exact fallFrame f off

private theorem branchMem (c : Context) (s : RAMMachine) (off dest : Nat) (take : Prop) [Decidable take] :
    (if take then jumped c off dest s else fellThrough c off s).mem = s.mem := by
  split <;> rfl

private theorem branchPC (c : Context) (s : RAMMachine) (off dest : Nat) (take : Prop) [Decidable take] :
    (if take then jumped c off dest s else fellThrough c off s).regs.get? .PC =
      some (relativeAddress c.p.base (if take then dest else off + 4)) := by
  split <;> simp only [jumped, fellThrough, *, if_true, if_false, read_put]

private def readAt (c : Context) (off : Nat) (a : Address) : TraceEvent :=
  (relativeAddress c.p.base off, some (a, 8), none)

private def writeAt (c : Context) (off : Nat) (a : Address) : TraceEvent :=
  (relativeAddress c.p.base off, none, some (a, 8))

private def pureAt (c : Context) (off : Nat) : TraceEvent :=
  (relativeAddress c.p.base off, none, none)

private theorem joined {c : Context} {s t u : RAMMachine} {a b : List TraceEvent}
    (h : Fetched c.p.base s a t) (h' : Fetched c.p.base t b u) :
    Fetched c.p.base s (a ++ b) u := by
  induction h with
  | done => exact h'
  | next obs step _ ih => exact .next obs step (ih h')

private theorem replay (c : Context) (s after : RAMMachine) (off : Nat) (next : Address)
    (hi : off ∈ offsets) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (full : isRVC (halfword off) = false)
    (extent : off + 4 ≤ bytes.length)
    (event : observeAt c.p.base s = some ev)
    (effect : (executeSite (instructionAt off)).run (stage c off s) =
      .ok (.Retire_Success ()) after)
    (dest : after.regs.get? .nextPC = some next) :
    Fetched c.p.base s [ev] (put after .PC next) := by
  have loaded := fetchAt c off hi frame.1 pc
  simp only [full, Bool.false_eq_true, if_false, highHalf, if_pos extent] at loaded
  have misa : s.regs.get? .misa = some 0x800000000014112d#64 :=
    (frame.1.1 .misa (by simp [ScratchRegister])).symm.trans c.misa
  have decoded := decodeAt s off hi (landingDisabled c frame.1) misa
  exact .next event (retire_base executeSite _ _ _ _ pc loaded decoded effect dest) (.done _)

private theorem execStraight (c : Context) (s : RAMMachine) (off : Nat)
    (reg : Register) (x : RegisterType reg) (hn : reg ≠ .nextPC)
    (hi : off ∈ offsets) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (full : isRVC (halfword off) = false) (extent : off + 4 ≤ bytes.length)
    (event : observeAt c.p.base s = some ev)
    (effect : (executeSite (instructionAt off)).run (stage c off s) =
      .ok (.Retire_Success ()) (put (stage c off s) reg x)) :
    Fetched c.p.base s [ev] (straight c off s reg x) := by
  apply replay c s _ off _ hi frame pc full extent event effect
  rw [read_put_other _ _ _ _ (Ne.symm hn)]
  simp only [stage, read_put, relativeAdvance]

private theorem pureEvent (c : Context) (s : RAMMachine) (off : Nat)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off)) (bound : off < 2^64)
    (plain : off ≠ 0 ∧ off ≠ 4 ∧ off ≠ 12 ∧ off ≠ 16 ∧ off ≠ 20 ∧ off ≠ 100) :
    observeAt c.p.base s = some (pureAt c off) := by
  simp only [observeAt, pc, bind, Option.bind, relativeDelta, Nat.mod_eq_of_lt bound]
  rcases plain with ⟨h0, h4, h12, h16, h20, h100⟩
  simp [pureAt, h0, h4, h12, h16, h20, h100]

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


private def branching (c : Context) (off dest : Nat) (s : RAMMachine) (take : Prop) [Decidable take] :=
  if take then jumped c off dest s else fellThrough c off s

private theorem execBranch (c : Context) (s : RAMMachine) (off dest : Nat) (imm : BitVec 13)
    (rs1 rs2 : regidx) (op : bop) (lhs rhs : Word) (take : Prop) [Decidable take]
    (supports : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (cmp : branchCond lhs rhs op = decide take)
    (exactIns : instructionAt off = .BTYPE (imm, rs2, rs1, op))
    (hi : off ∈ offsets) (hj : dest ∈ offsets) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (full : isRVC (halfword off) = false) (extent : off + 4 ≤ bytes.length)
    (plain : off ≠ 0 ∧ off ≠ 4 ∧ off ≠ 12 ∧ off ≠ 16 ∧ off ≠ 20 ∧ off ≠ 100)
    (delta : BitVec.ofNat 64 off + sign_extend (m := 64) imm = BitVec.ofNat 64 dest)
    (left : (rX_bits rs1).run (stage c off s) = .ok lhs (stage c off s))
    (right : (rX_bits rs2).run (stage c off s) = .ok rhs (stage c off s)) :
    Fetched c.p.base s [pureAt c off] (branching c off dest s take) := by
  have jumpAddr : relativeAddress c.p.base off + sign_extend (m := 64) imm =
      relativeAddress c.p.base dest := by
    simp only [relativeAddress, BitVec.add_assoc, delta]
  have effect := executeBranch (stage c off s) (relativeAddress c.p.base off) imm rs1 rs2 lhs rhs
    ((stageSame c s off .PC (by decide)).trans pc) left right
    (by rw [jumpAddr]; exact c.codeAligned dest hj)
    (zca_of_frame (stageFrame frame off).1 c.misa) op supports
  have bound : off < 2^64 := by
    have len : bytes.length = 120 := by decide
    omega
  have event := pureEvent c s off pc bound plain
  rw [cmp, jumpAddr] at effect
  by_cases takeIt : take
  · simp only [takeIt, if_true, decide_true] at effect
    simp only [branching, if_pos takeIt]
    apply replay c s (put (stage c off s) .nextPC (relativeAddress c.p.base dest))
      off _ hi frame pc full extent event
    · rw [exactIns]
      rcases supports with rfl | rfl | rfl | rfl <;> exact effect
    · exact read_put _ _ _
  · simp only [takeIt, if_false, decide_false, Bool.false_eq_true] at effect
    simp only [branching, if_neg takeIt]
    apply replay c s (stage c off s) off _ hi frame pc full extent event
    · rw [exactIns]
      rcases supports with rfl | rfl | rfl | rfl <;> exact effect
    · simp only [stage, read_put, relativeAdvance]


private theorem shiftCount (k : Nat) (bound : k < 64) :
    (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) 5 0).toNat = k := by
  change ((BitVec.ofNat 64 k).extractLsb' 0 6).toNat = k
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

private theorem addNegOne (k : Nat) :
    BitVec.ofNat 64 (k + 1) + (-1#64) = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]
  rw [show (BitVec.ofNat 64 1) + (-1#64) = 0#64 by decide, BitVec.add_zero]

private theorem wordEq (a b : Word) : (a == b) = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by simp)

private theorem wordNe (a b : Word) : (a != b) = decide (a ≠ b) :=
  Bool.eq_iff_iff.mpr (by simp)


private theorem exec0 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (memory : s.mem = c.p.entry.mem)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 0))
    (pointer : s.regs.get? .x11 = some c.p.sentPtr) :
    Fetched c.p.base s [readAt c 0 (c.p.sentPtr)] (straight c 0 s .x11 (sentWord c)) := by
  have source : (rX_bits (r 11)).run (stage c 0 s) = .ok c.p.sentPtr (stage c 0 s) := by
    have h := (stageSame c s 0 .x11 (by decide)).trans pointer
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ h]
  apply execStraight c s 0 .x11 (sentWord c) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · simp only [observeAt, pc, bind, Option.bind]
    rw [relativeDelta]
    simp [readAt, pointer, recoveryOffset, windowOffset, thresholdOffset]
  · change (execute_LOAD 0 (r 11) (r 11) false 8).run (stage c 0 s) = _
    apply executeLoad
    · exact readMapped c (r 11) c.p.sentPtr 0 (c.p.sentPtr)
        (by simp [recoveryOffset, windowOffset, thresholdOffset]) (Or.inl rfl)
        (c.sentExtent.1) (stageFrame frame 0).1 memory source
    · rfl

private theorem exec4 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (memory : s.mem = c.p.entry.mem)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 4))
    (pointer : s.regs.get? .x10 = some c.p.cc) :
    Fetched c.p.base s [readAt c 4 (c.p.cc + recoveryOffset)] (straight c 4 s .x13 ((before c).recovery)) := by
  have source : (rX_bits (r 10)).run (stage c 4 s) = .ok c.p.cc (stage c 4 s) := by
    have h := (stageSame c s 4 .x10 (by decide)).trans pointer
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ h]
  apply execStraight c s 4 .x13 ((before c).recovery) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · simp only [observeAt, pc, bind, Option.bind]
    rw [relativeDelta]
    simp [readAt, pointer, recoveryOffset, windowOffset, thresholdOffset]
  · change (execute_LOAD 16 (r 10) (r 13) false 8).run (stage c 4 s) = _
    apply executeLoad
    · exact readMapped c (r 10) c.p.cc 16 (c.p.cc + recoveryOffset)
        (by simp [recoveryOffset, windowOffset, thresholdOffset]) (Or.inr (Or.inr (Or.inl rfl)))
        (alignedOffset _ 16 c.stateExtent.1 (by decide)) (stageFrame frame 4).1 memory source
    · rfl

private theorem exec12 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (memory : s.mem = c.p.entry.mem)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 12))
    (pointer : s.regs.get? .x12 = some c.p.sizePtr) :
    Fetched c.p.base s [readAt c 12 (c.p.sizePtr)] (straight c 12 s .x12 (ackedSize c)) := by
  have source : (rX_bits (r 12)).run (stage c 12 s) = .ok c.p.sizePtr (stage c 12 s) := by
    have h := (stageSame c s 12 .x12 (by decide)).trans pointer
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ h]
  apply execStraight c s 12 .x12 (ackedSize c) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · simp only [observeAt, pc, bind, Option.bind]
    rw [relativeDelta]
    simp [readAt, pointer, recoveryOffset, windowOffset, thresholdOffset]
  · change (execute_LOAD 0 (r 12) (r 12) false 8).run (stage c 12 s) = _
    apply executeLoad
    · exact readMapped c (r 12) c.p.sizePtr 0 (c.p.sizePtr)
        (by simp [recoveryOffset, windowOffset, thresholdOffset]) (Or.inr (Or.inl rfl))
        (c.sizeExtent.1) (stageFrame frame 12).1 memory source
    · rfl

private theorem exec16 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (memory : s.mem = c.p.entry.mem)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 16))
    (pointer : s.regs.get? .x10 = some c.p.cc) :
    Fetched c.p.base s [readAt c 16 (c.p.cc + windowOffset)] (straight c 16 s .x13 ((before c).window)) := by
  have source : (rX_bits (r 10)).run (stage c 16 s) = .ok c.p.cc (stage c 16 s) := by
    have h := (stageSame c s 16 .x10 (by decide)).trans pointer
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ h]
  apply execStraight c s 16 .x13 ((before c).window) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · simp only [observeAt, pc, bind, Option.bind]
    rw [relativeDelta]
    simp [readAt, pointer, recoveryOffset, windowOffset, thresholdOffset]
  · change (execute_LOAD 0 (r 10) (r 13) false 8).run (stage c 16 s) = _
    apply executeLoad
    · exact readMapped c (r 10) c.p.cc 0 (c.p.cc + windowOffset)
        (by simp [recoveryOffset, windowOffset, thresholdOffset]) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        (alignedOffset _ 0 c.stateExtent.1 (by decide)) (stageFrame frame 16).1 memory source
    · rfl

private theorem exec20 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (memory : s.mem = c.p.entry.mem)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 20))
    (pointer : s.regs.get? .x10 = some c.p.cc) :
    Fetched c.p.base s [readAt c 20 (c.p.cc + thresholdOffset)] (straight c 20 s .x14 ((before c).threshold)) := by
  have source : (rX_bits (r 10)).run (stage c 20 s) = .ok c.p.cc (stage c 20 s) := by
    have h := (stageSame c s 20 .x10 (by decide)).trans pointer
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x10 _ h]
  apply execStraight c s 20 .x14 ((before c).threshold) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · simp only [observeAt, pc, bind, Option.bind]
    rw [relativeDelta]
    simp [readAt, pointer, recoveryOffset, windowOffset, thresholdOffset]
  · change (execute_LOAD 8 (r 10) (r 14) false 8).run (stage c 20 s) = _
    apply executeLoad
    · exact readMapped c (r 10) c.p.cc 8 (c.p.cc + thresholdOffset)
        (by simp [recoveryOffset, windowOffset, thresholdOffset]) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        (alignedOffset _ 8 c.stateExtent.1 (by decide)) (stageFrame frame 20).1 memory source
    · rfl

private theorem exec32 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 32))
      :
    Fetched c.p.base s [pureAt c 32] (straight c 32 s .x14 (1200)) := by
  apply execStraight c s 32 .x14 (1200) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 32 pc (by decide) (by decide)
  · change (execute_ITYPE 1200 (r 0) (r 14) .ADDI).run (stage c 32 s) = _
    rfl

private theorem exec48 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 48))
      :
    Fetched c.p.base s [pureAt c 48] (straight c 48 s .x14 (64)) := by
  apply execStraight c s 48 .x14 (64) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 48 pc (by decide) (by decide)
  · change (execute_ITYPE 64 (r 0) (r 14) .ADDI).run (stage c 48 s) = _
    rfl

private theorem exec52 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 52))
      :
    Fetched c.p.base s [pureAt c 52] (straight c 52 s .x15 (0)) := by
  apply execStraight c s 52 .x15 (0) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 52 pc (by decide) (by decide)
  · change (execute_ITYPE 0 (r 0) (r 15) .ADDI).run (stage c 52 s) = _
    rfl

private theorem exec56 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 56))
    (k : Nat) (known14 : s.regs.get? .x14 = some (BitVec.ofNat 64 (k + 1))) :
    Fetched c.p.base s [pureAt c 56] (straight c 56 s .x14 (BitVec.ofNat 64 k)) := by
  have source14 : (rX_bits (r 14)).run (stage c 56 s) = .ok (BitVec.ofNat 64 (k + 1)) (stage c 56 s) := by
    have h := (stageSame c s 56 .x14 (by decide)).trans known14
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ h]
  apply execStraight c s 56 .x14 (BitVec.ofNat 64 k) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 56 pc (by decide) (by decide)
  · change (execute_ITYPE 4095 (r 14) (r 14) .ADDI).run (stage c 56 s) = _
    simp only [execute_ITYPE, run_bind, run_pure, source14]
    rw [show sign_extend (m := 64) (4095 : BitVec 12) = -1#64 from rfl, addNegOne]
    rfl

private theorem exec60 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 60))
    (q : Word) (known15 : s.regs.get? .x15 = some q) :
    Fetched c.p.base s [pureAt c 60] (straight c 60 s .x15 (q <<< (1 : Nat))) := by
  have source15 : (rX_bits (r 15)).run (stage c 60 s) = .ok q (stage c 60 s) := by
    have h := (stageSame c s 60 .x15 (by decide)).trans known15
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ h]
  apply execStraight c s 60 .x15 (q <<< (1 : Nat)) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 60 pc (by decide) (by decide)
  · change (execute_SHIFTIOP 1 (r 15) (r 15) .SLLI).run (stage c 60 s) = _
    simp only [execute_SHIFTIOP, run_bind, run_pure, source15]
    rfl

private theorem exec64 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 64))
    (n : Word) (k : Nat) (bound : k < 64) (known12 : s.regs.get? .x12 = some n) (known14 : s.regs.get? .x14 = some (BitVec.ofNat 64 k)) :
    Fetched c.p.base s [pureAt c 64] (straight c 64 s .x16 (n >>> k)) := by
  have source12 : (rX_bits (r 12)).run (stage c 64 s) = .ok n (stage c 64 s) := by
    have h := (stageSame c s 64 .x12 (by decide)).trans known12
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ h]
  have source14 : (rX_bits (r 14)).run (stage c 64 s) = .ok (BitVec.ofNat 64 k) (stage c 64 s) := by
    have h := (stageSame c s 64 .x14 (by decide)).trans known14
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ h]
  apply execStraight c s 64 .x16 (n >>> k) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 64 pc (by decide) (by decide)
  · change (execute_RTYPE (r 14) (r 12) (r 16) .SRL).run (stage c 64 s) = _
    simp only [execute_RTYPE, run_bind, run_pure, source12, source14]
    rw [show Sail.shift_bits_right n
        (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) ((Functions.log2_xlen : Int) - 1).toNat 0) = n >>> k by
      change n >>> (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) 5 0).toNat = _
      rw [shiftCount k bound]]
    rfl

private theorem exec72 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 72))
    (d : Word) (k : Nat) (bound : k < 64) (known13 : s.regs.get? .x13 = some d) (known14 : s.regs.get? .x14 = some (BitVec.ofNat 64 k)) :
    Fetched c.p.base s [pureAt c 72] (straight c 72 s .x16 (d <<< k)) := by
  have source13 : (rX_bits (r 13)).run (stage c 72 s) = .ok d (stage c 72 s) := by
    have h := (stageSame c s 72 .x13 (by decide)).trans known13
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ h]
  have source14 : (rX_bits (r 14)).run (stage c 72 s) = .ok (BitVec.ofNat 64 k) (stage c 72 s) := by
    have h := (stageSame c s 72 .x14 (by decide)).trans known14
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ h]
  apply execStraight c s 72 .x16 (d <<< k) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 72 pc (by decide) (by decide)
  · change (execute_RTYPE (r 14) (r 13) (r 16) .SLL).run (stage c 72 s) = _
    simp only [execute_RTYPE, run_bind, run_pure, source13, source14]
    rw [show Sail.shift_bits_left d
        (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) ((Functions.log2_xlen : Int) - 1).toNat 0) = d <<< k by
      change d <<< (Sail.BitVec.extractLsb (BitVec.ofNat 64 k) 5 0).toNat = _
      rw [shiftCount k bound]]
    rfl

private theorem exec76 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 76))
    (n u : Word) (known12 : s.regs.get? .x12 = some n) (known16 : s.regs.get? .x16 = some u) :
    Fetched c.p.base s [pureAt c 76] (straight c 76 s .x12 (n - u)) := by
  have source12 : (rX_bits (r 12)).run (stage c 76 s) = .ok n (stage c 76 s) := by
    have h := (stageSame c s 76 .x12 (by decide)).trans known12
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ h]
  have source16 : (rX_bits (r 16)).run (stage c 76 s) = .ok u (stage c 76 s) := by
    have h := (stageSame c s 76 .x16 (by decide)).trans known16
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ h]
  apply execStraight c s 76 .x12 (n - u) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 76 pc (by decide) (by decide)
  · change (execute_RTYPE (r 16) (r 12) (r 12) .SUB).run (stage c 76 s) = _
    simp only [execute_RTYPE, run_bind, run_pure, source12, source16]
    rfl

private theorem exec80 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 80))
    (q : Word) (known15 : s.regs.get? .x15 = some q) :
    Fetched c.p.base s [pureAt c 80] (straight c 80 s .x15 (q + 1)) := by
  have source15 : (rX_bits (r 15)).run (stage c 80 s) = .ok q (stage c 80 s) := by
    have h := (stageSame c s 80 .x15 (by decide)).trans known15
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ h]
  apply execStraight c s 80 .x15 (q + 1) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 80 pc (by decide) (by decide)
  · change (execute_ITYPE 1 (r 15) (r 15) .ADDI).run (stage c 80 s) = _
    simp only [execute_ITYPE, run_bind, run_pure, source15]
    rfl

private theorem exec88 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 88))
    (q : Word) (known15 : s.regs.get? .x15 = some q) :
    Fetched c.p.base s [pureAt c 88] (straight c 88 s .x12 (q)) := by
  have source15 : (rX_bits (r 15)).run (stage c 88 s) = .ok q (stage c 88 s) := by
    have h := (stageSame c s 88 .x15 (by decide)).trans known15
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ h]
  apply execStraight c s 88 .x12 (q) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 88 pc (by decide) (by decide)
  · change (execute_ITYPE 0 (r 15) (r 12) .ADDI).run (stage c 88 s) = _
    simp only [execute_ITYPE, run_bind, run_pure, source15]
    rw [show sign_extend (m := 64) (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    rfl

private theorem exec92 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 92))
    (d g : Word) (known13 : s.regs.get? .x13 = some d) (known12 : s.regs.get? .x12 = some g) :
    Fetched c.p.base s [pureAt c 92] (straight c 92 s .x12 (d + g)) := by
  have source13 : (rX_bits (r 13)).run (stage c 92 s) = .ok d (stage c 92 s) := by
    have h := (stageSame c s 92 .x13 (by decide)).trans known13
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ h]
  have source12 : (rX_bits (r 12)).run (stage c 92 s) = .ok g (stage c 92 s) := by
    have h := (stageSame c s 92 .x12 (by decide)).trans known12
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ h]
  apply execStraight c s 92 .x12 (d + g) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 92 pc (by decide) (by decide)
  · change (execute_RTYPE (r 12) (r 13) (r 12) .ADD).run (stage c 92 s) = _
    simp only [execute_RTYPE, run_bind, run_pure, source13, source12]
    rfl

private theorem exec104 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 104))
      :
    Fetched c.p.base s [pureAt c 104] (straight c 104 s .x10 (0)) := by
  apply execStraight c s 104 .x10 (0) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 104 pc (by decide) (by decide)
  · change (execute_ITYPE 0 (r 0) (r 10) .ADDI).run (stage c 104 s) = _
    rfl

private theorem exec112 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 112))
      :
    Fetched c.p.base s [pureAt c 112] (straight c 112 s .x10 (invalidArgument)) := by
  apply execStraight c s 112 .x10 (invalidArgument) (by decide) (by decide) frame pc
    (by decide +kernel) (by decide)
  · exact pureEvent c s 112 pc (by decide) (by decide)
  · change (execute_ITYPE 2 (r 0) (r 10) .ADDI).run (stage c 112 s) = _
    rfl

private theorem exec8 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 8))
    (prior sent : Word) (left : s.regs.get? .x13 = some prior)
    (right : s.regs.get? .x11 = some sent) :
    Fetched c.p.base s [pureAt c 8] (branching c 8 104 s (sent.toNat ≤ prior.toNat)) := by
  have l : (rX_bits (r 13)).run (stage c 8 s) = .ok prior (stage c 8 s) := by
    have h := (stageSame c s 8 .x13 (by decide)).trans left
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ h]
  have rr : (rX_bits (r 11)).run (stage c 8 s) = .ok sent (stage c 8 s) := by
    have h := (stageSame c s 8 .x11 (by decide)).trans right
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x11 _ h]
  exact execBranch c s 8 104 96 (r 13) (r 11) .BGEU prior sent _
    (by simp) (rfl) rfl (by decide) (by decide) frame pc (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) l rr

private theorem exec24 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 24))
    (d threshold : Word) (left : s.regs.get? .x13 = some d)
    (right : s.regs.get? .x14 = some threshold) :
    Fetched c.p.base s [pureAt c 24] (branching c 24 92 s (d.toNat < threshold.toNat)) := by
  have l : (rX_bits (r 13)).run (stage c 24 s) = .ok d (stage c 24 s) := by
    have h := (stageSame c s 24 .x13 (by decide)).trans left
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ h]
  have rr : (rX_bits (r 14)).run (stage c 24 s) = .ok threshold (stage c 24 s) := by
    have h := (stageSame c s 24 .x14 (by decide)).trans right
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ h]
  exact execBranch c s 24 92 68 (r 13) (r 14) .BLTU d threshold _
    (by simp) (rfl) rfl (by decide) (by decide) frame pc (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) l rr

private theorem exec28 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 28))
    (d : Word) (left : s.regs.get? .x13 = some d)
     :
    Fetched c.p.base s [pureAt c 28] (branching c 28 112 s (d = 0)) := by
  have l : (rX_bits (r 13)).run (stage c 28 s) = .ok d (stage c 28 s) := by
    have h := (stageSame c s 28 .x13 (by decide)).trans left
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ h]
  have rr : (rX_bits (r 0)).run (stage c 28 s) = .ok 0 (stage c 28 s) := rfl
  exact execBranch c s 28 112 84 (r 13) (r 0) .BEQ d 0 _
    (by simp) (wordEq d 0) rfl (by decide) (by decide) frame pc (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) l rr

private theorem exec40 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 40))
    (high : Word) (left : s.regs.get? .x15 = some high)
     :
    Fetched c.p.base s [pureAt c 40] (branching c 40 112 s (high ≠ 0)) := by
  have l : (rX_bits (r 15)).run (stage c 40 s) = .ok high (stage c 40 s) := by
    have h := (stageSame c s 40 .x15 (by decide)).trans left
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x15 _ h]
  have rr : (rX_bits (r 0)).run (stage c 40 s) = .ok 0 (stage c 40 s) := rfl
  exact execBranch c s 40 112 72 (r 15) (r 0) .BNE high 0 _
    (by simp) (wordNe high 0) rfl (by decide) (by decide) frame pc (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) l rr

private theorem exec68 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 68))
    (shifted d : Word) (left : s.regs.get? .x16 = some shifted)
    (right : s.regs.get? .x13 = some d) :
    Fetched c.p.base s [pureAt c 68] (branching c 68 84 s (shifted.toNat < d.toNat)) := by
  have l : (rX_bits (r 16)).run (stage c 68 s) = .ok shifted (stage c 68 s) := by
    have h := (stageSame c s 68 .x16 (by decide)).trans left
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x16 _ h]
  have rr : (rX_bits (r 13)).run (stage c 68 s) = .ok d (stage c 68 s) := by
    have h := (stageSame c s 68 .x13 (by decide)).trans right
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ h]
  exact execBranch c s 68 84 16 (r 16) (r 13) .BLTU shifted d _
    (by simp) (rfl) rfl (by decide) (by decide) frame pc (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) l rr

private theorem exec84 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 84))
    (counter : Word) (left : s.regs.get? .x14 = some counter)
     :
    Fetched c.p.base s [pureAt c 84] (branching c 84 56 s (counter ≠ 0)) := by
  have l : (rX_bits (r 14)).run (stage c 84 s) = .ok counter (stage c 84 s) := by
    have h := (stageSame c s 84 .x14 (by decide)).trans left
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ h]
  have rr : (rX_bits (r 0)).run (stage c 84 s) = .ok 0 (stage c 84 s) := rfl
  exact execBranch c s 84 56 8164 (r 14) (r 0) .BNE counter 0 _
    (by simp) (wordNe counter 0) rfl (by decide) (by decide) frame pc (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) l rr

private theorem exec96 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 96))
    (sum prior : Word) (left : s.regs.get? .x12 = some sum)
    (right : s.regs.get? .x13 = some prior) :
    Fetched c.p.base s [pureAt c 96] (branching c 96 112 s (sum.toNat < prior.toNat)) := by
  have l : (rX_bits (r 12)).run (stage c 96 s) = .ok sum (stage c 96 s) := by
    have h := (stageSame c s 96 .x12 (by decide)).trans left
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ h]
  have rr : (rX_bits (r 13)).run (stage c 96 s) = .ok prior (stage c 96 s) := by
    have h := (stageSame c s 96 .x13 (by decide)).trans right
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x13 _ h]
  exact execBranch c s 96 112 16 (r 12) (r 13) .BLTU sum prior _
    (by simp) (rfl) rfl (by decide) (by decide) frame pc (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) l rr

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

private theorem lowMul (v : Word) :
    mult_to_bits_half .Signed .Signed v (1200 : Word) .Low =
      BitVec.ofNat 64 (datagramSize * v.toNat) := by
  change ((BitVec.ofInt 129 (v.toInt * (1200 : Word).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.mul_comm v]
  simp only [datagramSize, BitVec.ofNat_mul]
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

private theorem highMul (v : Word) :
    mult_to_bits_half .Unsigned .Unsigned v (1200 : Word) .High =
      BitVec.ofNat 64 (datagramSize * v.toNat / limit) := by
  change ((BitVec.ofInt 129 ((v.toNat : Int) * 1200)).extractLsb' 0 128).extractLsb' 64 64 = _
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb (w' := 0), BitVec.ushiftRight_zero,
    widthOfInt _ 128 129 (by decide)]
  change (BitVec.ofInt 128 ((v.toNat : Int) * (1200 : Nat))).extractLsb' 64 64 = _
  rw [← Int.natCast_mul, BitVec.ofInt_natCast, Nat.mul_comm v.toNat 1200]
  rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, datagramSize, limit,
    Nat.shiftRight_eq_div_pow]
  have bound : 1200 * v.toNat < 2 ^ 128 := by have hv := v.isLt; omega
  rw [Nat.mod_eq_of_lt bound]

private theorem highNonzero (v : Word) :
    BitVec.ofNat 64 (datagramSize * v.toNat / limit) ≠ 0 ↔ limit ≤ datagramSize * v.toNat := by
  have bound : datagramSize * v.toNat / limit < 2 ^ 64 := by
    apply Nat.div_lt_of_lt_mul
    unfold datagramSize limit
    have hv := v.isLt
    omega
  have h : (BitVec.ofNat 64 (datagramSize * v.toNat / limit)).toNat =
      datagramSize * v.toNat / limit := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
  constructor
  · intro nonzero
    by_cases large : limit ≤ datagramSize * v.toNat
    · exact large
    · exfalso
      apply nonzero
      apply BitVec.eq_of_toNat_eq
      rw [h, Nat.div_eq_of_lt (Nat.lt_of_not_ge large)]
      rfl
  · intro large zero
    have gone : datagramSize * v.toNat / limit = 0 := by
      rw [← h, zero]
      rfl
    unfold datagramSize limit at *
    omega

private theorem exec36 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 36))
    (n : Word) (num : s.regs.get? .x12 = some n) (m : s.regs.get? .x14 = some 1200) :
    Fetched c.p.base s [pureAt c 36]
      (straight c 36 s .x15 (BitVec.ofNat 64 (datagramSize * n.toNat / limit))) := by
  have srcNum : (rX_bits (r 12)).run (stage c 36 s) = .ok n (stage c 36 s) := by
    have h := (stageSame c s 36 .x12 (by decide)).trans num
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ h]
  have srcFactor : (rX_bits (r 14)).run (stage c 36 s) = .ok 1200 (stage c 36 s) := by
    have h := (stageSame c s 36 .x14 (by decide)).trans m
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ h]
  apply execStraight c s 36 .x15 _ (by decide) (by decide) frame pc (by decide +kernel) (by decide)
  · exact pureEvent c s 36 pc (by decide) (by decide)
  · change (execute_MUL (r 14) (r 12) (r 15) ⟨.High, .Unsigned, .Unsigned⟩).run _ = _
    simp only [execute_MUL, run_bind, srcNum, srcFactor, mul_op.signed_rs1, mul_op.signed_rs2,
      mul_op.result_part, run_pure]
    erw [highMul n]
    rfl

private theorem exec44 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 44))
    (n : Word) (num : s.regs.get? .x12 = some n) (m : s.regs.get? .x14 = some 1200) :
    Fetched c.p.base s [pureAt c 44]
      (straight c 44 s .x12 (BitVec.ofNat 64 (datagramSize * n.toNat))) := by
  have srcNum : (rX_bits (r 12)).run (stage c 44 s) = .ok n (stage c 44 s) := by
    have h := (stageSame c s 44 .x12 (by decide)).trans num
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ h]
  have srcFactor : (rX_bits (r 14)).run (stage c 44 s) = .ok 1200 (stage c 44 s) := by
    have h := (stageSame c s 44 .x14 (by decide)).trans m
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x14 _ h]
  apply execStraight c s 44 .x12 _ (by decide) (by decide) frame pc (by decide +kernel) (by decide)
  · exact pureEvent c s 44 pc (by decide) (by decide)
  · change (execute_MUL (r 14) (r 12) (r 12) ⟨.Low, .Signed, .Signed⟩).run _ = _
    simp only [execute_MUL, run_bind, srcNum, srcFactor, mul_op.signed_rs1, mul_op.signed_rs2,
      mul_op.result_part, run_pure]
    erw [lowMul n]
    rfl

private theorem straightMem (c : Context) (off : Nat) (s : RAMMachine) (reg : Register)
    (v : RegisterType reg) : (straight c off s reg v).mem = s.mem := rfl

private theorem branchingSame (c : Context) (off dst : Nat) (s : RAMMachine)
    (take : Prop) [Decidable take] (reg : Register) (hp : reg ≠ .PC) (hn : reg ≠ .nextPC) :
    (branching c off dst s take).regs.get? reg = s.regs.get? reg :=
  branchSame c s off dst reg hp hn take

private theorem branchingFrame (c : Context) (off dst : Nat) (s : RAMMachine)
    (take : Prop) [Decidable take] (f : Frame c s) :
    Frame c (branching c off dst s take) := branchFrame c s off dst f take

private theorem branchingPC (c : Context) (off dst : Nat) (s : RAMMachine)
    (take : Prop) [Decidable take] :
    (branching c off dst s take).regs.get? .PC =
      some (relativeAddress c.p.base (if take then dst else off + 4)) :=
  branchPC c s off dst take

private theorem branchingMem (c : Context) (off dst : Nat) (s : RAMMachine)
    (take : Prop) [Decidable take] : (branching c off dst s take).mem = s.mem :=
  branchMem c s off dst take

private theorem keptStraight {c : Context} {s : RAMMachine} (f : Frame c s) (off : Nat)
    (reg : Register) (v : RegisterType reg)
    (scratch : ScratchRegister reg := by simp [ScratchRegister])
    (notKept : ¬ Kept reg := by simp [Kept]) :
    Frame c (straight c off s reg v) := straightFrame f off reg v scratch notKept

private theorem rawZero (k : Nat) (bound : k < 64) :
    BitVec.ofNat 64 k = 0 ↔ k = 0 := by
  constructor
  · intro eq
    have bits := congrArg BitVec.toNat eq
    change k % 2^64 = 0 at bits
    omega
  · rintro rfl
    rfl

private def loopHead := [56, 60, 64, 68]
private def loopSubtract := [72, 76, 80]
private def loopBack := [84]

private def digitRemainder (d n : Word) (k : Nat) : Word :=
  if d.toNat ≤ (n >>> k).toNat then n - (d <<< k) else n

private def digitQuotient (d n q : Word) (k : Nat) : Word :=
  if d.toNat ≤ (n >>> k).toNat then (q <<< (1 : Nat)) + 1 else q <<< (1 : Nat)

private theorem loopTail (c : Context) (s : RAMMachine) (k : Nat) (n d q cc : Word)
    (frame : Frame c s) (pc : s.regs.get? .PC = some (relativeAddress c.p.base 84))
    (counter : s.regs.get? .x14 = some (BitVec.ofNat 64 k)) (bound : k < 64)
    (nr : s.regs.get? .x12 = some (digitRemainder d n k))
    (dr : s.regs.get? .x13 = some d)
    (qr : s.regs.get? .x15 = some (digitQuotient d n q k))
    (cr : s.regs.get? .x10 = some cc) :
    ∃ t, Fetched c.p.base s [pureAt c 84] t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base (if k = 0 then 88 else 56)) ∧
      t.regs.get? .x14 = some (BitVec.ofNat 64 k) ∧
      t.regs.get? .x12 = some (digitRemainder d n k) ∧ t.regs.get? .x13 = some d ∧
      t.regs.get? .x15 = some (digitQuotient d n q k) ∧ t.regs.get? .x10 = some cc ∧
      Frame c t ∧ t.mem = s.mem := by
  let selected := BitVec.ofNat 64 k ≠ 0
  let t := branching c 84 56 s selected
  refine ⟨t, exec84 c s frame pc _ counter, ?_, ?_, ?_, ?_, ?_, ?_,
    branchingFrame c 84 56 s selected frame, branchingMem c 84 56 s selected⟩
  · have hp := branchingPC c 84 56 s selected
    by_cases hk : k = 0
    · have h : ¬ selected := by
        intro ne
        exact ne ((rawZero k bound).mpr hk)
      simpa only [if_neg h, if_pos hk] using hp
    · have h : selected := fun z => hk ((rawZero k bound).mp z)
      simpa only [if_pos h, if_neg hk] using hp
  all_goals
    rw [branchingSame c 84 56 s selected _ (by decide) (by decide)]
    assumption

private theorem loopDigit (c : Context) (s : RAMMachine) (k : Nat) (n d q cc : Word)
    (frame : Frame c s) (pc : s.regs.get? .PC = some (relativeAddress c.p.base 56))
    (bound : k < 64) (counter : s.regs.get? .x14 = some (BitVec.ofNat 64 (k + 1)))
    (nr : s.regs.get? .x12 = some n) (dr : s.regs.get? .x13 = some d)
    (qr : s.regs.get? .x15 = some q) (cr : s.regs.get? .x10 = some cc) :
    ∃ t, Fetched c.p.base s ((loopHead ++
      (if d.toNat ≤ (n >>> k).toNat then loopSubtract else []) ++ loopBack).map (pureAt c)) t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base (if k = 0 then 88 else 56)) ∧
      t.regs.get? .x14 = some (BitVec.ofNat 64 k) ∧
      t.regs.get? .x12 = some (digitRemainder d n k) ∧ t.regs.get? .x13 = some d ∧
      t.regs.get? .x15 = some (digitQuotient d n q k) ∧ t.regs.get? .x10 = some cc ∧
      Frame c t ∧ t.mem = s.mem := by
  let a := straight c 56 s .x14 (BitVec.ofNat 64 k)
  let b := straight c 60 a .x15 (q <<< (1 : Nat))
  let v := straight c 64 b .x16 (n >>> k)
  let shifted := n >>> k
  let choose := shifted.toNat < d.toNat
  let w := branching c 68 84 v choose
  have af : Frame c a := keptStraight frame 56 .x14 _
  have bf : Frame c b := keptStraight af 60 .x15 _
  have vf : Frame c v := keptStraight bf 64 .x16 _
  have wf : Frame c w := branchingFrame c 68 84 v choose vf
  have pathA := exec56 c s frame pc k counter
  have pathB := exec60 c a af (straightPC _ _ _ _ _) q
    ((straightSame c s 56 .x14 _ .x15 (by decide) (by decide) (by decide)).trans qr)
  have pathC := exec64 c b bf (straightPC _ _ _ _ _) n k bound
    (by simpa (config := {decide := true}) only [b, a, straightSame] using nr)
    (by simp (config := {decide := true}) only [b, a, straightSame, straightOwn])
  have pathV := exec68 c v vf (straightPC _ _ _ _ _) shifted d
    (straightOwn _ _ _ _ _ (by decide))
    (by simpa (config := {decide := true}) only [v, b, a, straightSame] using dr)
  have head := joined (c := c) pathA (joined (c := c) pathB (joined (c := c) pathC pathV))
  have wCount : w.regs.get? .x14 = some (BitVec.ofNat 64 k) := by
    simp (config := {decide := true}) only [w, v, b, a, branchingSame, straightOwn, straightSame]
  have wNum : w.regs.get? .x12 = some n := by
    simpa (config := {decide := true}) only [w, v, b, a, branchingSame, straightSame] using nr
  have wDiv : w.regs.get? .x13 = some d := by
    simpa (config := {decide := true}) only [w, v, b, a, branchingSame, straightSame] using dr
  have wQuo : w.regs.get? .x15 = some (q <<< (1 : Nat)) := by
    simp (config := {decide := true}) only [w, v, b, a, branchingSame, straightOwn, straightSame]
  have wCC : w.regs.get? .x10 = some cc := by
    simpa (config := {decide := true}) only [w, v, b, a, branchingSame, straightSame] using cr
  have wMem : w.mem = s.mem := by simp only [w, v, b, a, branchingMem, straightMem]
  by_cases take : d.toNat ≤ (n >>> k).toNat
  · have skip : ¬ choose := Nat.not_lt_of_ge take
    have wp : w.regs.get? .PC = some (relativeAddress c.p.base 72) := by
      simp only [w, branchingPC, if_neg skip]
    let x := straight c 72 w .x16 (d <<< k)
    let y := straight c 76 x .x12 (n - (d <<< k))
    let z := straight c 80 y .x15 ((q <<< (1 : Nat)) + 1)
    have xf : Frame c x := keptStraight wf 72 .x16 _
    have yf : Frame c y := keptStraight xf 76 .x12 _
    have zf : Frame c z := keptStraight yf 80 .x15 _
    have pathX := exec72 c w wf wp d k bound wDiv wCount
    have pathY := exec76 c x xf (straightPC _ _ _ _ _) n (d <<< k)
      (by simpa (config := {decide := true}) only [x, straightSame] using wNum)
      (straightOwn _ _ _ _ _ (by decide))
    have pathZ := exec80 c y yf (straightPC _ _ _ _ _) (q <<< (1 : Nat))
      (by simpa (config := {decide := true}) only [y, x, straightSame] using wQuo)
    obtain ⟨t, tail, tp, tn, tr, td, tq, tc, tf, tm⟩ :=
      loopTail c z k n d q cc zf (straightPC _ _ _ _ _)
        (by simpa (config := {decide := true}) only [z, y, x, straightSame] using wCount)
        bound
        (by simp (config := {decide := true}) only [z, y, digitRemainder, if_pos take, straightOwn, straightSame])
        (by simpa (config := {decide := true}) only [z, y, x, straightSame] using wDiv)
        (by simp (config := {decide := true}) only [z, digitQuotient, if_pos take, straightOwn])
        (by simpa (config := {decide := true}) only [z, y, x, straightSame] using wCC)
    refine ⟨t, ?_, tp, tn, tr, td, tq, tc, tf, ?_⟩
    · simpa only [loopHead, loopSubtract, loopBack, if_pos take, List.map_append] using
        joined (c := c) head (joined (c := c) pathX (joined (c := c) pathY (joined (c := c) pathZ tail)))
    · rw [tm, show z.mem = w.mem from rfl, wMem]
  · have skip : choose := Nat.lt_of_not_ge take
    have wp : w.regs.get? .PC = some (relativeAddress c.p.base 84) := by
      simp only [w, branchingPC, if_pos skip]
    obtain ⟨t, tail, tp, tn, tr, td, tq, tc, tf, tm⟩ :=
      loopTail c w k n d q cc wf wp wCount bound
        (by simpa only [digitRemainder, if_neg take] using wNum) wDiv
        (by simpa only [digitQuotient, if_neg take] using wQuo) wCC
    refine ⟨t, ?_, tp, tn, tr, td, tq, tc, tf, tm.trans wMem⟩
    simpa only [loopHead, loopBack, if_neg take, List.append_nil, List.map_append]
      using joined (c := c) head tail

private theorem runDivision (c : Context) (s : RAMMachine) (k : Nat) (n d q cc : Word)
    (frame : Frame c s) (pc : s.regs.get? .PC = some (relativeAddress c.p.base 56))
    (bound : k < 64) (counter : s.regs.get? .x14 = some (BitVec.ofNat 64 (k + 1)))
    (nr : s.regs.get? .x12 = some n) (dr : s.regs.get? .x13 = some d)
    (qr : s.regs.get? .x15 = some q) (cr : s.regs.get? .x10 = some cc) :
    ∃ t, Fetched c.p.base s
      ((divisionSites loopHead loopSubtract loopBack d (k + 1) n).map (pureAt c)) t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base 88) ∧
      t.regs.get? .x15 = some (divideWords d (k + 1) q n) ∧ t.regs.get? .x13 = some d ∧
      t.regs.get? .x10 = some cc ∧ Frame c t ∧ t.mem = s.mem := by
  induction k generalizing s n q with
  | zero =>
    obtain ⟨t, path, out, _, _, div, quo, cc', fr, mem⟩ :=
      loopDigit c s 0 n d q cc frame pc bound counter nr dr qr cr
    refine ⟨t, ?_, out, ?_, div, cc', fr, mem⟩
    · by_cases choose : d.toNat ≤ (n >>> (0 : Nat)).toNat
      · simpa only [divisionSites, if_pos choose, List.append_nil] using path
      · simpa only [divisionSites, if_neg choose, List.append_nil] using path
    · by_cases choose : d.toNat ≤ (n >>> (0 : Nat)).toNat
      · simpa only [divideWords, digitQuotient, if_pos choose] using quo
      · simpa only [divideWords, digitQuotient, if_neg choose] using quo
  | succ k ih =>
    obtain ⟨t, path, out, count, rem, div, quo, cc', fr, mem⟩ :=
      loopDigit c s (k + 1) n d q cc frame pc bound counter nr dr qr cr
    have hpc : t.regs.get? .PC = some (relativeAddress c.p.base 56) := out
    obtain ⟨u, tail, exit, quotient, divisor, cc'', frame', memory⟩ := ih t
      (digitRemainder d n (k + 1)) (digitQuotient d n q (k + 1)) fr hpc (by omega)
      count rem div quo cc'
    refine ⟨u, ?_, exit, ?_, divisor, cc'', frame', memory.trans mem⟩
    · have total := joined (c := c) path tail
      by_cases choose : d.toNat ≤ (n >>> (k + 1)).toNat
      · simpa only [divisionSites, digitRemainder, if_pos choose, List.map_append, List.append_assoc]
          using total
      · simpa only [divisionSites, digitRemainder, if_neg choose, List.append_nil,
          List.map_append, List.append_assoc] using total
    · by_cases choose : d.toNat ≤ (n >>> (k + 1)).toNat
      · simpa only [divideWords, digitRemainder, digitQuotient, if_pos choose] using quotient
      · simpa only [divideWords, digitRemainder, digitQuotient, if_neg choose] using quotient

private theorem execBoot (c : Context) :
    ∃ t, Fetched c.p.base c.p.entry
      [readAt c 0 c.p.sentPtr, readAt c 4 (c.p.cc + recoveryOffset), pureAt c 8] t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base (if outsideRecovery (before c) (sentWord c)
        then 12 else 104)) ∧ t.regs.get? .x10 = some c.p.cc ∧ t.regs.get? .x12 = some c.p.sizePtr ∧
      Frame c t ∧ t.mem = c.p.entry.mem := by
  let s := c.p.entry
  let a := straight c 0 s .x11 (sentWord c)
  let b := straight c 4 a .x13 (before c).recovery
  let take := (sentWord c).toNat ≤ (before c).recovery.toNat
  let t := branching c 8 104 b take
  have e0 : s.regs.get? .PC = some (relativeAddress c.p.base 0) := by simpa [relativeAddress] using c.pc
  have aF : Frame c a := keptStraight (initialFrame c) 0 .x11 _
  have bF : Frame c b := keptStraight aF 4 .x13 _
  have h0 := exec0 c s (initialFrame c) rfl e0 c.sent
  have h4 := exec4 c a aF rfl (straightPC _ _ _ _ _)
    (by simpa (config := {decide := true}) only [a, straightSame] using c.cc)
  have h8 := exec8 c b bF (straightPC _ _ _ _ _) (before c).recovery (sentWord c)
    (straightOwn _ _ _ _ _ (by decide))
    (by simp (config := {decide := true}) only [b, a, straightSame, straightOwn])
  refine ⟨t, joined (c := c) h0 (joined (c := c) h4 h8), ?_, ?_, ?_,
    branchingFrame c 8 104 b take bF, ?_⟩
  · have hp := branchingPC c 8 104 b take
    by_cases epoch : outsideRecovery (before c) (sentWord c)
    · have no : ¬ take := Nat.not_le_of_gt epoch
      simpa only [if_pos epoch, if_neg no] using hp
    · have yes : take := Nat.le_of_not_gt epoch
      simpa only [if_neg epoch, if_pos yes] using hp
  · simpa (config := {decide := true}) only [t, b, a, branchingSame, straightSame] using c.cc
  · simpa (config := {decide := true}) only [t, b, a, branchingSame, straightSame] using c.sizeReg
  · simp only [t, b, a, branchingMem, straightMem]
    rfl

private theorem execGrowth (c : Context) (s : RAMMachine)
    (memory : s.mem = c.p.entry.mem) (frame : Frame c s) (pc : s.regs.get? .PC = some (relativeAddress c.p.base 12))
    (cc : s.regs.get? .x10 = some c.p.cc) (ptr : s.regs.get? .x12 = some c.p.sizePtr) :
    ∃ t, Fetched c.p.base s [readAt c 12 c.p.sizePtr, readAt c 16 (c.p.cc + windowOffset),
      readAt c 20 (c.p.cc + thresholdOffset), pureAt c 24] t ∧
      t.regs.get? .PC = some (relativeAddress c.p.base (if avoidance (before c) then 28 else 92)) ∧
      t.regs.get? .x10 = some c.p.cc ∧ t.regs.get? .x12 = some (ackedSize c) ∧
      t.regs.get? .x13 = some (before c).window ∧ Frame c t ∧ t.mem = s.mem := by
  let a := straight c 12 s .x12 (ackedSize c)
  let b := straight c 16 a .x13 (before c).window
  let v := straight c 20 b .x14 (before c).threshold
  let take := (before c).window.toNat < (before c).threshold.toNat
  let t := branching c 24 92 v take
  have aF : Frame c a := keptStraight frame 12 .x12 _
  have bF : Frame c b := keptStraight aF 16 .x13 _
  have vF : Frame c v := keptStraight bF 20 .x14 _
  have h12 := exec12 c s frame memory pc ptr
  have h16 := exec16 c a aF memory (straightPC _ _ _ _ _)
    (by simpa (config := {decide := true}) only [a, straightSame] using cc)
  have h20 := exec20 c b bF memory (straightPC _ _ _ _ _)
    (by simpa (config := {decide := true}) only [b, a, straightSame] using cc)
  have h24 := exec24 c v vF (straightPC _ _ _ _ _) (before c).window (before c).threshold
    (by simp (config := {decide := true}) only [v, b, straightSame, straightOwn])
    (straightOwn _ _ _ _ _ (by decide))
  refine ⟨t, joined (c := c) h12 (joined (c := c) h16 (joined (c := c) h20 h24)), ?_, ?_, ?_, ?_,
    branchingFrame c 24 92 v take vF, ?_⟩
  · have hp := branchingPC c 24 92 v take
    by_cases avoid : avoidance (before c)
    · have no : ¬ take := Nat.not_lt_of_ge avoid
      simpa only [if_pos avoid, if_neg no] using hp
    · have yes : take := Nat.lt_of_not_ge avoid
      simpa only [if_neg avoid, if_pos yes] using hp
  · simpa (config := {decide := true}) only [t, v, b, a, branchingSame, straightSame] using cc
  · simp (config := {decide := true}) only [t, v, b, a, branchingSame, straightSame, straightOwn]
  · simp (config := {decide := true}) only [t, v, b, branchingSame, straightSame, straightOwn]
  · simp only [t, v, b, a, branchingMem, straightMem]

private def product (n : Word) : Nat := datagramSize * n.toNat

private def prepSites (d n : Word) : List Nat :=
  [28] ++ (if d = 0 then [] else
    [32, 36, 40] ++ if limit ≤ product n then [] else [44, 48, 52])

private theorem execPrep (c : Context) (s : RAMMachine) (n d : Word)
    (frame : Frame c s) (pc : s.regs.get? .PC = some (relativeAddress c.p.base 28))
    (cc : s.regs.get? .x10 = some c.p.cc) (num : s.regs.get? .x12 = some n)
    (divisor : s.regs.get? .x13 = some d) :
    ∃ t, Fetched c.p.base s ((prepSites d n).map (pureAt c)) t ∧
      Frame c t ∧ t.mem = s.mem ∧ t.regs.get? .x10 = some c.p.cc ∧ t.regs.get? .x13 = some d ∧
      (if d = 0 ∨ limit ≤ product n then
        t.regs.get? .PC = some (relativeAddress c.p.base 112)
      else t.regs.get? .PC = some (relativeAddress c.p.base 56) ∧
        t.regs.get? .x12 = some (BitVec.ofNat 64 (product n)) ∧
        t.regs.get? .x14 = some 64 ∧ t.regs.get? .x15 = some 0) := by
  let a := branching c 28 112 s (d = 0)
  have h28 := exec28 c s frame pc d divisor
  have af : Frame c a := branchingFrame c 28 112 s (d = 0) frame
  have am : a.mem = s.mem := branchingMem c 28 112 s (d = 0)
  have ap := branchingPC c 28 112 s (d = 0)
  have ac : a.regs.get? .x10 = some c.p.cc := by
    simpa (config := {decide := true}) only [a, branchingSame] using cc
  have ad : a.regs.get? .x13 = some d := by
    simpa (config := {decide := true}) only [a, branchingSame] using divisor
  by_cases zero : d = 0
  · refine ⟨a, ?_, af, am, ac, ad, ?_⟩
    · simpa only [prepSites, if_pos zero, List.append_nil] using h28
    · simpa only [if_pos zero, if_pos (Or.inl zero : d = 0 ∨ limit ≤ product n)] using ap
  · let b := straight c 32 a .x14 1200
    let high := BitVec.ofNat 64 (product n / limit)
    let v := straight c 36 b .x15 high
    let w := branching c 40 112 v (high ≠ 0)
    have bf : Frame c b := keptStraight af 32 .x14 _
    have vf : Frame c v := keptStraight bf 36 .x15 _
    have wf : Frame c w := branchingFrame c 40 112 v (high ≠ 0) vf
    have h32 := exec32 c a af (by simpa only [if_neg zero] using ap)
    have h36 := exec36 c b bf (straightPC _ _ _ _ _) n
      (by simpa (config := {decide := true}) only [b, a, branchingSame, straightSame] using num)
      (straightOwn _ _ _ _ _ (by decide))
    have h40 := exec40 c v vf (straightPC _ _ _ _ _) high (straightOwn _ _ _ _ _ (by decide))
    have first := joined (c := c) h28 (joined (c := c) h32 (joined (c := c) h36 h40))
    have wm : w.mem = s.mem := by simp only [w, v, b, a, branchingMem, straightMem]
    have wc : w.regs.get? .x10 = some c.p.cc := by
      simpa (config := {decide := true}) only [w, v, b, branchingSame, straightSame] using ac
    have wd : w.regs.get? .x13 = some d := by
      simpa (config := {decide := true}) only [w, v, b, branchingSame, straightSame] using ad
    have wp := branchingPC c 40 112 v (high ≠ 0)
    by_cases over : limit ≤ product n
    · have hu : high ≠ 0 := (highNonzero n).mpr over
      refine ⟨w, ?_, wf, wm, wc, wd, ?_⟩
      · simpa only [prepSites, if_neg zero, if_pos over, List.map_append, List.append_nil] using first
      · simpa only [if_pos (Or.inr over : d = 0 ∨ limit ≤ product n), if_pos hu] using wp
    · have hu : ¬ high ≠ 0 := fun hn => over ((highNonzero n).mp hn)
      let x := straight c 44 w .x12 (BitVec.ofNat 64 (product n))
      let y := straight c 48 x .x14 64
      let t := straight c 52 y .x15 0
      have xf : Frame c x := keptStraight wf 44 .x12 _
      have yf : Frame c y := keptStraight xf 48 .x14 _
      have tf : Frame c t := keptStraight yf 52 .x15 _
      have h44 := exec44 c w wf (by simpa only [if_neg hu] using wp) n
        (by simpa (config := {decide := true}) only [w, v, b, a, branchingSame, straightSame] using num)
        (by simp (config := {decide := true}) only [w, v, b, branchingSame, straightSame, straightOwn])
      have h48 := exec48 c x xf (straightPC _ _ _ _ _)
      have h52 := exec52 c y yf (straightPC _ _ _ _ _)
      have path := joined (c := c) first (joined (c := c) h44 (joined (c := c) h48 h52))
      refine ⟨t, ?_, tf, ?_, ?_, ?_, ?_⟩
      · simpa only [prepSites, if_neg zero, if_neg over, List.map_append] using path
      · exact wm
      · simpa (config := {decide := true}) only [t, y, x, straightSame] using wc
      · simpa (config := {decide := true}) only [t, y, x, straightSame] using wd
      · simp only [if_neg (fun h : d = 0 ∨ limit ≤ product n => h.elim zero over)]
        refine ⟨straightPC _ _ _ _ _, ?_, ?_, straightOwn _ _ _ _ _ (by decide)⟩
        all_goals simp (config := {decide := true}) only [t, y, x, straightSame, straightOwn]

private theorem executeStore (s t : RAMMachine) (data : Word)
    (read : (rX_bits (r 12)).run s = .ok data s)
    (write : (vmem_write (r 10) 0 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE 0 (r 12) (r 10) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    exact BitVec.setWidth_eq _
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

private theorem writeMapped (c : Context) (s : RAMMachine) (frame : Frame c s)
    (p : s.regs.get? .x10 = some c.p.cc) (value : Word)
    (data : (rX_bits (r 12)).run s = .ok value s) :
    (execute_STORE 0 (r 12) (r 10) 8).run s =
      .ok (.Retire_Success ()) (patchWord s c.physicalWindow value) := by
  have rp : (rX_bits (r 10)).run s = .ok c.p.cc s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 _ p]
  have lease := c.store s frame.1
  have unm := lease.unmasked
  have aligned : (c.p.cc + windowOffset).toNat % 8 = 0 := alignedOffset _ 0 c.stateExtent.1 (by decide)
  have writes := virtualWordWrite lease aligned value
  have access : (vmem_write (r 10) 0 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s c.physicalWindow value) := by
    change (rX_bits (.Regidx 10#5)).run s = .ok c.p.cc s at rp
    simp only [EStateM.run] at rp unm writes
    rw [show c.p.cc + windowOffset = c.p.cc from BitVec.add_zero _] at unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure,
      windowOffset]
  exact executeStore s _ value data access

private def stored (c : Context) (s : RAMMachine) (value : Word) : RAMMachine :=
  put (patchWord (stage c 100 s) c.physicalWindow value) .PC (relativeAddress c.p.base 104)

private theorem storeFrame (c : Context) (s : RAMMachine) (f : Frame c s) (value : Word) :
    Frame c (stored c s value) := by
  have st := stageFrame f 100
  have patch : Frame c (patchWord (stage c 100 s) c.physicalWindow value) := by
    refine ⟨frame_trans st.1 (frame_patchWord _ _ _ _ c.physicalSeparate), ?_⟩
    intro reg kept
    rw [patchRegs]
    exact st.2 reg kept
  exact frameWrite patch .PC (by simp [Kept]) (by simp [ScratchRegister]) _

private theorem exec100 (c : Context) (s : RAMMachine) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 100))
    (cc : s.regs.get? .x10 = some c.p.cc) (out : Word) (data : s.regs.get? .x12 = some out) :
    Fetched c.p.base s [writeAt c 100 (c.p.cc + windowOffset)] (stored c s out) := by
  have n : (stage c 100 s).regs.get? .x12 = some out :=
    (stageSame c s 100 .x12 (by decide)).trans data
  have src : (rX_bits (r 12)).run (stage c 100 s) = .ok out (stage c 100 s) := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x12 _ n]
  apply replay c s (patchWord (stage c 100 s) c.physicalWindow out) 100 _
    (by decide) frame pc (by decide +kernel) (by decide)
  · simp only [observeAt, pc, bind, Option.bind]
    rw [relativeDelta]
    simp [writeAt, cc, windowOffset]
  · exact writeMapped c (stage c 100 s) (stageFrame frame 100)
      ((stageSame c s 100 .x10 (by decide)).trans cc) out src
  · rw [patchRegs]
    simp only [stage, read_put, relativeAdvance]

private def returnTrace (c : Context) (bad : Bool) : List TraceEvent :=
  [pureAt c (if bad then 112 else 104), pureAt c (if bad then 116 else 108)]

private theorem returnJump (c : Context) (s : RAMMachine) (off : Nat) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base off))
    (site : off = 108 ∨ off = 116) :
    ∃ t, Fetched c.p.base s [pureAt c off] t ∧
      t.regs.get? .PC = some c.p.target ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      Frame c t ∧ t.mem = s.mem := by
  let a := stage c off s
  let b := put a .nextPC c.p.target
  let t := put b .PC c.p.target
  have af := stageFrame frame off
  have link : a.regs.get? .x1 = some c.p.target := (af.2 .x1 (by simp [Kept])).trans c.ra
  have effect := run_link_return a c.p.target (relativeAddress c.p.base off + 4#64) link
    (read_put _ _ _) c.target (zca_of_frame af.1 c.misa) (landingDisabled c af.1)
  have path : Fetched c.p.base s [pureAt c off] t := by
    rcases site with rfl | rfl <;>
      exact replay c s b _ _ (by decide) frame pc (by decide +kernel) (by decide)
        (pureEvent c s _ pc (by decide) (by decide)) effect (read_put _ _ _)
  exact ⟨t, path, read_put _ _ _, by
    simp only [t, b, a, read_put_other _ _ _ _ (show Register.x10 ≠ .PC by decide),
      read_put_other _ _ _ _ (show Register.x10 ≠ .nextPC by decide)]
    exact stageSame c s off .x10 (by decide),
    frameWrite (frameWrite af .nextPC (by simp [Kept]) (by simp [ScratchRegister]) _) .PC
      (by simp [Kept]) (by simp [ScratchRegister]) _, rfl⟩

private theorem execReturn (c : Context) (s : RAMMachine) (bad : Bool) (frame : Frame c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base (if bad then 112 else 104)))
    (status : (transition (before c) (sentWord c) (ackedSize c)).status = if bad then invalidArgument else 0) :
    ∃ t, Fetched c.p.base s (returnTrace c bad) t ∧ NormalReturn c t ∧ t.mem = s.mem := by
  cases bad
  · let v := straight c 104 s .x10 0
    have h := exec104 c s frame pc
    obtain ⟨t, tail, tp, ts, tf, tm⟩ := returnJump c v 108 (keptStraight frame 104 .x10 _)
      (straightPC _ _ _ _ _) (.inl rfl)
    refine ⟨t, joined (c := c) h tail, ⟨tp, ?_, ?_⟩, tm⟩
    · rw [ts, status]
      exact straightOwn _ _ _ _ _ (by decide)
    · intro reg a b f g i j k l m
      exact tf.2 reg ⟨a, b, f, g, i, j, k, l, m⟩
  · let v := straight c 112 s .x10 invalidArgument
    have h := exec112 c s frame pc
    obtain ⟨t, tail, tp, ts, tf, tm⟩ := returnJump c v 116 (keptStraight frame 112 .x10 _)
      (straightPC _ _ _ _ _) (.inr rfl)
    refine ⟨t, joined (c := c) h tail, ⟨tp, ?_, ?_⟩, tm⟩
    · rw [ts, status]
      exact straightOwn _ _ _ _ _ (by decide)
    · intro reg a b f g i j k l m
      exact tf.2 reg ⟨a, b, f, g, i, j, k, l, m⟩

private theorem sumWrap (d g : Word) : (d + g).toNat < d.toNat ↔ limit ≤ d.toNat + g.toNat := by
  rw [BitVec.toNat_add]
  have hd := d.isLt
  have hg := g.isLt
  unfold limit
  omega

private def endTrace (c : Context) : List TraceEvent :=
  [pureAt c 92, pureAt c 96] ++
    (if updatesWindow (before c) (sentWord c) (ackedSize c) then
      [writeAt c 100 (c.p.cc + windowOffset)] ++ returnTrace c false
    else returnTrace c true)

private theorem finishGrowth (c : Context) (s : RAMMachine) (g : Word)
    (frame : Frame c s) (memory : s.mem = c.p.entry.mem)
    (pc : s.regs.get? .PC = some (relativeAddress c.p.base 92))
    (cc : s.regs.get? .x10 = some c.p.cc) (grow : s.regs.get? .x12 = some g)
    (old : s.regs.get? .x13 = some (before c).window)
    (epoch : outsideRecovery (before c) (sentWord c))
    (valid : ¬ (avoidance (before c) ∧ ((before c).window = 0 ∨
      limit ≤ datagramSize * (ackedSize c).toNat)))
    (gain : g.toNat = (if avoidance (before c) then
      datagramSize * (ackedSize c).toNat / (before c).window.toNat else (ackedSize c).toNat)) :
    ∃ t, Fetched c.p.base s (endTrace c) t ∧ t.mem = referenceMemory c ∧ NormalReturn c t := by
  let d := (before c).window
  let sum := d + g
  let a := straight c 92 s .x12 sum
  let wrap := sum.toNat < d.toNat
  let v := branching c 96 112 a wrap
  have af : Frame c a := keptStraight frame 92 .x12 _
  have vf : Frame c v := branchingFrame c 96 112 a wrap af
  have vm : v.mem = c.p.entry.mem := by simpa only [v, a, branchingMem, straightMem] using memory
  have vp := branchingPC c 96 112 a wrap
  have h92 := exec92 c s frame pc d g old grow
  have h96 := exec96 c a af (straightPC _ _ _ _ _) sum d
    (straightOwn _ _ _ _ _ (by decide))
    (by simpa (config := {decide := true}) only [a, straightSame] using old)
  have head := joined (c := c) h92 h96
  obtain ⟨ref, update⟩ := afterChecks (before c) (sentWord c) (ackedSize c) g epoch valid gain
  by_cases fits : d.toNat + g.toNat < limit
  · change (before c).window.toNat + g.toNat < limit at fits
    have nowrap : ¬ wrap := fun h => Nat.not_le_of_gt fits ((sumWrap d g).mp h)
    have up : updatesWindow (before c) (sentWord c) (ackedSize c) = true :=
      update.trans (decide_eq_true fits)
    have sumPc : v.regs.get? .PC = some (relativeAddress c.p.base 100) := by
      simpa only [if_neg nowrap] using vp
    let w := stored c v sum
    have h100 := exec100 c v vf sumPc
      (by simpa (config := {decide := true}) only [v, a, branchingSame, straightSame] using cc)
      sum (by simp (config := {decide := true}) only [v, a, branchingSame, straightOwn])
    have wf := storeFrame c v vf sum
    have wp : w.regs.get? .PC = some (relativeAddress c.p.base 104) := read_put _ _ _
    have good : (transition (before c) (sentWord c) (ackedSize c)).status = 0 := by
      simpa only [if_pos fits] using congrArg Result.status ref
    obtain ⟨t, tail, normal, mem⟩ := execReturn c w false wf wp good
    refine ⟨t, ?_, ?_, normal⟩
    · simpa only [endTrace, up, ite_true, List.append_assoc] using
        joined (c := c) head (joined (c := c) h100 tail)
    · rw [mem, referenceMemory, up]
      simp only [if_pos fits] at ref
      rw [ref]
      exact patchMemCongr c.physicalWindow sum vm
  · change ¬ (before c).window.toNat + g.toNat < limit at fits
    have over : wrap := (sumWrap d g).mpr (Nat.le_of_not_gt fits)
    have up : updatesWindow (before c) (sentWord c) (ackedSize c) = false :=
      update.trans (decide_eq_false fits)
    have bad : (transition (before c) (sentWord c) (ackedSize c)).status = invalidArgument := by
      simpa only [if_neg fits] using congrArg Result.status ref
    obtain ⟨t, tail, normal, mem⟩ := execReturn c v true vf (by simpa only [if_pos over] using vp) bad
    refine ⟨t, ?_, ?_, normal⟩
    · simpa only [endTrace, up, Bool.false_eq_true, if_false] using joined (c := c) head tail
    · rw [mem, vm, referenceMemory, up]
      rfl

private theorem expectedTraceBound (c : Context) : (expectedTrace c).length ≤ 640 := by
  have divBound := divisionSites_bound [56, 60, 64, 68] [72, 76, 80] [84]
    (before c).window 64 (BitVec.ofNat 64 (datagramSize * (ackedSize c).toNat))
  change (divisionSites _ _ _ _ _ _).length ≤ 512 at divBound
  unfold expectedTrace
  dsimp only
  repeat' first
    | split <;> simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
    | omega

private theorem riscvContract : Contract := by
  intro c
  have bound := expectedTraceBound c
  obtain ⟨boot, bootPath, bootPC, bootCC, bootSize, bootFrame, bootMem⟩ := execBoot c
  by_cases epoch : outsideRecovery (before c) (sentWord c)
  · obtain ⟨input, inputPath, inputPC, inputCC, inputNum, inputDiv, inputFrame, inputMem⟩ :=
      execGrowth c boot bootMem bootFrame (by simpa only [if_pos epoch] using bootPC) bootCC bootSize
    have head := joined (c := c) bootPath inputPath
    have memory := inputMem.trans bootMem
    by_cases avoid : avoidance (before c)
    · let n := ackedSize c
      let d := (before c).window
      obtain ⟨prep, prepPath, prepFrame, prepMem, prepCC, prepDiv, prepKind⟩ :=
        execPrep c input n d inputFrame (by simpa only [if_pos avoid] using inputPC)
          inputCC inputNum inputDiv
      have prepMemory := prepMem.trans memory
      have head' := joined (c := c) head prepPath
      have reject (bad : d = 0 ∨ limit ≤ product n) :
          ∃ t, Fetched c.p.base prep (returnTrace c true) t ∧
            NormalReturn c t ∧ t.mem = referenceMemory c := by
        obtain ⟨ref, update⟩ := invalidPrep (before c) (sentWord c) n epoch avoid bad
        obtain ⟨t, path, normal, mem⟩ := execReturn c prep true prepFrame
          (by simpa only [if_pos bad] using prepKind) (congrArg Result.status ref)
        refine ⟨t, path, normal, ?_⟩
        rw [referenceMemory, update]
        exact mem.trans prepMemory
      by_cases zero : (before c).window = 0
      · obtain ⟨t, tail, normal, mem⟩ := reject (.inl zero)
        refine ⟨t, ?_, mem, normal, bound⟩
        have z : d = 0 := zero
        simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_pos zero, prepSites, if_pos z,
          returnTrace, if_true, List.append_nil, List.map_cons, List.map_nil,
          List.append_assoc, readAt, pureAt] using joined (c := c) head' tail
      · by_cases high : limit ≤ datagramSize * (ackedSize c).toNat
        · obtain ⟨t, tail, normal, mem⟩ := reject (.inr high)
          refine ⟨t, ?_, mem, normal, bound⟩
          have z : d ≠ 0 := zero
          have h : limit ≤ product n := high
          simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_neg zero, if_pos high,
            prepSites, if_neg z, if_pos h, returnTrace, if_true, List.append_nil,
            List.map_cons, List.map_nil, List.append_assoc, readAt, pureAt] using joined (c := c) head' tail
        · have z : d ≠ 0 := zero
          have h : ¬ limit ≤ product n := high
          have ready : ¬ (d = 0 ∨ limit ≤ product n) := fun e => e.elim z h
          simp only [if_neg ready] at prepKind
          obtain ⟨pp, pr, pk, pq⟩ := prepKind
          let p := BitVec.ofNat 64 (product n)
          let g := divideWords d 64 0 p
          obtain ⟨v, dv, vp, vq, vd, vc, vf, vm⟩ := runDivision c prep 63 p d 0 c.p.cc
            prepFrame pp (by decide) pk pr prepDiv pq prepCC
          let w := straight c 88 v .x12 g
          have move := exec88 c v vf vp g vq
          have wf : Frame c w := keptStraight vf 88 .x12 _
          have wp : w.regs.get? .PC = some (relativeAddress c.p.base 92) := straightPC _ _ _ _ _
          have valid : ¬ (avoidance (before c) ∧ ((before c).window = 0 ∨
              limit ≤ datagramSize * (ackedSize c).toNat)) :=
            fun e => e.2.elim zero high
          have gn : g.toNat = (if avoidance (before c) then
              datagramSize * (ackedSize c).toNat / (before c).window.toNat else (ackedSize c).toNat) := by
            rw [if_pos avoid]
            exact machineQuotient_toNat _ _ zero (Nat.lt_of_not_ge high)
          obtain ⟨t, tail, mem, normal⟩ := finishGrowth c w g wf (vm.trans prepMemory) wp
            (by simpa (config := {decide := true}) only [w, straightSame] using vc)
            (straightOwn _ _ _ _ _ (by decide))
            (by simpa (config := {decide := true}) only [w, straightSame] using vd)
            epoch valid gn
          refine ⟨t, ?_, mem, normal, bound⟩
          have path := joined (c := c) head' (joined (c := c) dv (joined (c := c) move tail))
          have h' : ¬ limit ≤ datagramSize * n.toNat := h
          simpa only [expectedTrace, if_pos epoch, if_pos avoid, if_neg zero, if_neg high,
            prepSites, if_neg z, if_neg h, if_neg h', endTrace, loopHead, loopSubtract, loopBack,
            List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            readAt, writeAt, pureAt, returnTrace, if_true, Bool.false_eq_true, if_false, p, product] using path
    · obtain ⟨t, tail, mem, normal⟩ := finishGrowth c input (ackedSize c) inputFrame memory
        (by simpa only [if_neg avoid] using inputPC) inputCC inputNum inputDiv epoch
        (fun h => avoid h.1) (by simp only [if_neg avoid])
      refine ⟨t, ?_, mem, normal, bound⟩
      simpa only [expectedTrace, if_pos epoch, if_neg avoid, endTrace,
        returnTrace, if_true, Bool.false_eq_true, if_false, List.append_assoc, readAt, writeAt, pureAt]
        using joined (c := c) head tail
  · obtain ⟨ref, update⟩ := noReaction (before c) (sentWord c) (ackedSize c) epoch
    obtain ⟨t, tail, normal, mem⟩ := execReturn c boot false bootFrame
      (by simpa only [if_neg epoch] using bootPC) (congrArg Result.status ref)
    refine ⟨t, ?_, ?_, normal, bound⟩
    · simpa only [expectedTrace, if_neg epoch, returnTrace, Bool.false_eq_true, if_false, readAt, pureAt]
        using joined (c := c) bootPath tail
    · rw [referenceMemory, update]
      exact mem.trans bootMem

theorem quic_cc_acked.equal : Expected := by
  constructor <;> exact riscvContract

/-- A committed update with a different destination byte retires all the way
to the caller and changes that physical byte. -/
theorem quic_cc_acked.mutates_window (c : Context) (i : Nat) (byte : i < 8)
    (commit : updatesWindow (before c) (sentWord c) (ackedSize c) = true)
    (changed : c.p.entry.mem[(c.physicalWindow + BitVec.ofNat 64 i).toNat]? ≠
      some (((transition (before c) (sentWord c) (ackedSize c)).state.window >>> (8 * i)).setWidth 8)) :
    ∃ t, Fetched c.p.base c.p.entry (expectedTrace c) t ∧ NormalReturn c t ∧
      ¬ WordUnchanged c.p.entry t c.physicalWindow := by
  obtain ⟨t, path, memory, returned, _⟩ := riscvContract c
  refine ⟨t, path, returned, fun same => changed ?_⟩
  have unchanged := same i byte
  rw [memory] at unchanged
  simpa only [referenceMemory, commit, if_true, patchWord_byte _ _ _ _ byte] using unchanged.symm

#print axioms quic_cc_acked.equal
#print axioms quic_cc_acked.mutates_window

/-- The pinned Sail dispatcher reduced at each decoded PC, with the Linux
ordinary-memory interpretation applied only to the selected handler. -/
private def selectedHandlers : List (SailM ExecutionResult) :=
  [rvDispatch[instructionAt 0], rvDispatch[instructionAt 4],
   rvDispatch[instructionAt 8], rvDispatch[instructionAt 12],
   rvDispatch[instructionAt 16], rvDispatch[instructionAt 20],
   rvDispatch[instructionAt 24], rvDispatch[instructionAt 28],
   rvDispatch[instructionAt 32], rvDispatch[instructionAt 36],
   rvDispatch[instructionAt 40], rvDispatch[instructionAt 44],
   rvDispatch[instructionAt 48], rvDispatch[instructionAt 52],
   rvDispatch[instructionAt 56], rvDispatch[instructionAt 60],
   rvDispatch[instructionAt 64], rvDispatch[instructionAt 68],
   rvDispatch[instructionAt 72], rvDispatch[instructionAt 76],
   rvDispatch[instructionAt 80], rvDispatch[instructionAt 84],
   rvDispatch[instructionAt 88], rvDispatch[instructionAt 92],
   rvDispatch[instructionAt 96], rvDispatch[instructionAt 100],
   rvDispatch[instructionAt 104], rvDispatch[instructionAt 108],
   rvDispatch[instructionAt 112], rvDispatch[instructionAt 116]]

theorem executeAt_agrees (off : Nat) (inImage : off ∈ offsets) :
    executeSite (instructionAt off) = selectedHandlers[off / 4]?.getD (pure (.Illegal_Instruction ())) := by
  rcases siteCases off inImage with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Quic.CCAcked.RISCV64

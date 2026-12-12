import Proofs.QuicLayoutRVDecode
import Proofs.QuicLayoutArithmetic

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

/-- Architectural integer register operands appearing in the layout leaf. -/
inductive Arg where
  | zero
  | t0
  | t1
  | t2
  | a0
  | a1
  | a2
  | a3
  | a6
  | a7
  deriving DecidableEq

def Arg.index : Arg → regidx
  | .zero => r 0
  | .t0 => r 5
  | .t1 => r 6
  | .t2 => r 7
  | .a0 => r 10
  | .a1 => r 11
  | .a2 => r 12
  | .a3 => r 13
  | .a6 => r 16
  | .a7 => r 17

def Arg.read (s : RAMMachine) : Arg → Option Address
  | .zero => some 0
  | .t0 => s.regs.get? .x5
  | .t1 => s.regs.get? .x6
  | .t2 => s.regs.get? .x7
  | .a0 => s.regs.get? .x10
  | .a1 => s.regs.get? .x11
  | .a2 => s.regs.get? .x12
  | .a3 => s.regs.get? .x13
  | .a6 => s.regs.get? .x16
  | .a7 => s.regs.get? .x17

def Arg.write (s : RAMMachine) (v : Address) : Arg → RAMMachine
  | .zero => s
  | .t0 => put s .x5 v
  | .t1 => put s .x6 v
  | .t2 => put s .x7 v
  | .a0 => put s .x10 v
  | .a1 => put s .x11 v
  | .a2 => put s .x12 v
  | .a3 => put s .x13 v
  | .a6 => put s .x16 v
  | .a7 => put s .x17 v

theorem readArg (s : RAMMachine) (a : Arg) (v : Address) (value : a.read s = some v) :
    (rX_bits a.index).run s = .ok v s := by
  cases a
  · simp only [Arg.read, Option.some.injEq] at value
    subst v
    rfl
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 v value]
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 v value]
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 v value]
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v value]
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v value]
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 v value]
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v value]
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x16 v value]
  · simp [Arg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 v value]

theorem writeArg (s : RAMMachine) (a : Arg) (v : Address) :
    (wX_bits a.index v).run s = .ok () (a.write s v) := by
  cases a <;> rfl

theorem nextPC_writeArg (s : RAMMachine) (a : Arg) (v : Address) :
    (a.write s v).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases a <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem readArg_atPC (s : RAMMachine) (a : Arg) (pc : Address) :
    a.read (put s .PC pc) = a.read s := by
  cases a <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem readArg_atNext (s : RAMMachine) (a : Arg) (pc : Address) :
    a.read (put s .nextPC pc) = a.read s := by
  cases a <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem readArg_written (s : RAMMachine) (a b : Arg) (v : Address) :
    b.read (a.write s v) =
      if a = b ∧ a ≠ .zero then some v else b.read s := by
  cases a <;> cases b <;> simp [Arg.read, Arg.write, read_put, read_put_other]

theorem writeArgFrame (footprint : Nat → Prop) (s : RAMMachine) (a : Arg) (v : Address) :
    ProtectedFrame footprint s (a.write s v) := by
  cases a <;> first | exact frame_refl _ _ | exact frame_put _ _ _ _ (by simp [ScratchRegister])

theorem writeArgMemory (s : RAMMachine) (a : Arg) (v : Address) :
    (a.write s v).mem = s.mem := by cases a <;> rfl

def addressAt (c : Context) (offset : Nat) : Address := c.pc + BitVec.ofNat 64 offset

theorem addressAt_add (c : Context) (offset width : Nat) :
    addressAt c offset + BitVec.ofNat 64 width = addressAt c (offset+width) := by
  simp [addressAt, BitVec.ofNat_add, BitVec.add_assoc]

structure AtSite (c : Context) (s : RAMMachine) (offset : Nat) : Prop where
  frame : ProtectedFrame c.footprint c.entry s
  pc : s.regs.get? .PC = some (addressAt c offset)

inductive BeforeReturn : RAMMachine → List Observation → RAMMachine → Prop where
  | nil (s) : BeforeReturn s [] s
  | next {s u v t width i trace}
      (loaded : fetchInstruction.run s = .ok (some (width, i)) u)
      (continues : isReturn i = false)
      (retired : (retireDecoded executeSite width i).run u = .ok true v)
      (remaining : BeforeReturn v trace t) :
      BeforeReturn s (observe s width i :: trace) t

theorem BeforeReturn.join {s t u : RAMMachine} {a b : List Observation}
    (head : BeforeReturn s a t) (tail : BeforeReturn t b u) :
    BeforeReturn s (a ++ b) u := by
  induction head with
  | nil => exact tail
  | next fetched ordinary retired rem ih => exact .next fetched ordinary retired (ih tail)

theorem BeforeReturn.thenReturn {s t u : RAMMachine} {a b : List Observation}
    (head : BeforeReturn s a t) (tail : Fetched t b u) : Fetched s (a ++ b) u := by
  induction head with
  | nil => exact tail
  | next fetched ordinary retired rem ih => exact .next fetched ordinary retired (ih tail)

def staged (c : Context) (s : RAMMachine) (off : Nat) : RAMMachine :=
  put s .nextPC (addressAt c off)

def writeAt (c : Context) (s : RAMMachine) (off : Nat) (dst : Arg) (word : Address) : RAMMachine :=
  put (dst.write (staged c s off) word) .PC (addressAt c off)

theorem stageFrame {c : Context} {s : RAMMachine} {off : Nat} (frame : AtSite c s off)
    (next : Nat) : ProtectedFrame c.footprint c.entry (staged c s next) :=
  frame_trans frame.frame (frame_put _ _ _ _ (by simp [ScratchRegister]))

theorem writeAtSite {c : Context} {s : RAMMachine} {off : Nat} (frame : AtSite c s off)
    (next : Nat) (dst : Arg) (word : Address) :
    AtSite c (writeAt c s next dst word) next :=
  ⟨frame_trans (stageFrame frame next) (frame_trans (writeArgFrame _ _ _ _)
    (frame_put _ _ _ _ (by simp [ScratchRegister]))), read_put _ _ _⟩

theorem writeAtRegister (c : Context) (s : RAMMachine) (next : Nat) (dst src : Arg) (word : Address) :
    src.read (writeAt c s next dst word) =
      if dst = src ∧ dst ≠ .zero then some word else src.read s := by
  rw [writeAt, readArg_atPC, readArg_written, staged, readArg_atNext]

/-- The scalar instruction is retired through Sail after a real linked fetch. -/
theorem retireWrite {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} {row : InstructionSite} (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (ordinary : isReturn row.instruction = false)
    (dst : Arg) (word : Address)
    (exec : (executeSite row.instruction).run (staged entry.context s (row.offset + row.encoding.width)) =
      .ok (.Retire_Success ()) (dst.write (staged entry.context s (row.offset + row.encoding.width)) word)) :
    BeforeReturn s [observe s row.encoding.width row.instruction]
      (writeAt entry.context s (row.offset + row.encoding.width) dst word) := by
  have fetched := fetchSite h listed start.frame start.pc
  have retired := retire_decoded executeSite row.encoding.width row.instruction
    (addressAt entry.context row.offset) (addressAt entry.context (row.offset + row.encoding.width))
    start.pc (by rw [addressAt_add]; exact exec)
    (by rw [nextPC_writeArg]; exact read_put _ _ _)
  exact .next fetched ordinary retired (.nil _)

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

private theorem lowMul (v w : Address) :
    mult_to_bits_half .Signed .Signed v w .Low = v * w := by
  change ((BitVec.ofInt 129 (v.toInt * w.toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

theorem addi (s : RAMMachine) (imm : BitVec 12) (src dst : Arg)
    (v : Address) (read : src.read s = some v) :
    (execute_ITYPE imm src.index dst.index .ADDI).run s =
      .ok (.Retire_Success ()) (dst.write s (v + imm.signExtend 64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, readArg s src v read]
  exact writeArg s dst _ ▸ rfl

theorem andi (s : RAMMachine) (imm : BitVec 12) (src dst : Arg)
    (v : Address) (read : src.read s = some v) :
    (execute_ITYPE imm src.index dst.index .ANDI).run s =
      .ok (.Retire_Success ()) (dst.write s (v &&& imm.signExtend 64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, readArg s src v read]
  exact writeArg s dst _ ▸ rfl

theorem addReg (s : RAMMachine) (src rhs dst : Arg)
    (v w : Address) (read : src.read s = some v) (other : rhs.read s = some w) :
    (execute_RTYPE rhs.index src.index dst.index .ADD).run s =
      .ok (.Retire_Success ()) (dst.write s (v + w)) := by
  simp only [execute_RTYPE, run_bind, run_pure, readArg s src v read, readArg s rhs w other]
  exact writeArg s dst _ ▸ rfl

theorem andReg (s : RAMMachine) (src rhs dst : Arg)
    (v w : Address) (read : src.read s = some v) (other : rhs.read s = some w) :
    (execute_RTYPE rhs.index src.index dst.index .AND).run s =
      .ok (.Retire_Success ()) (dst.write s (v &&& w)) := by
  simp only [execute_RTYPE, run_bind, run_pure, readArg s src v read, readArg s rhs w other]
  exact writeArg s dst _ ▸ rfl

theorem slli (s : RAMMachine) (imm : BitVec 6) (src dst : Arg)
    (v : Address) (read : src.read s = some v) :
    (execute_SHIFTIOP imm src.index dst.index .SLLI).run s =
      .ok (.Retire_Success ()) (dst.write s (v <<< imm.toNat)) := by
  simp only [execute_SHIFTIOP, run_bind, run_pure, readArg s src v read]
  have bits : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm := by
    apply BitVec.eq_of_toNat_eq
    simp [Sail.BitVec.extractLsb]
    exact Nat.mod_eq_of_lt imm.isLt
  rw [bits]
  exact writeArg s dst _ ▸ rfl

theorem lui (s : RAMMachine) (imm : BitVec 20) (dst : Arg) :
    (execute_UTYPE imm dst.index .LUI).run s =
      .ok (.Retire_Success ()) (dst.write s ((imm ++ 0#12).signExtend 64)) := by
  simp only [execute_UTYPE, run_bind, run_pure]
  exact writeArg s dst _ ▸ rfl

def multiply : mul_op := ⟨.Low, .Signed, .Signed⟩

theorem mulReg (s : RAMMachine) (src rhs dst : Arg)
    (v w : Address) (read : src.read s = some v) (other : rhs.read s = some w) :
    (execute_MUL rhs.index src.index dst.index multiply).run s =
      .ok (.Retire_Success ()) (dst.write s (v * w)) := by
  simp only [execute_MUL, run_bind, run_pure, readArg s src v read, readArg s rhs w other,
    multiply, mul_op.signed_rs1, mul_op.signed_rs2, mul_op.result_part]
  rw [writeArg]
  erw [lowMul]
  rfl

theorem wordRead {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} (frame : ProtectedFrame entry.context.footprint entry.context.entry s)
    (src dst : Arg) (ptr : Address) (read : src.read s = some ptr)
    (imm : BitVec 12) (offset : Nat)
    (offsetEq : sign_extend (m := 64) imm = BitVec.ofNat 64 offset)
    (alignment : (ptr + BitVec.ofNat 64 offset).toNat % 8 = 0)
    (grant : let address := ptr + BitVec.ofNat 64 offset
      entry.context.scope address 8 (.Load .Data) ∧
      OrdinaryRead entry.context.mapping entry.context.entry address 8 (.Load .Data) ∧
      (transform_effective_address (.Virtaddr address) (.Load .Data)).run entry.context.entry =
        .ok (.Virtaddr address) entry.context.entry) :
    (execute_LOAD imm src.index dst.index false 8).run s =
      .ok (.Retire_Success ()) (dst.write s
        (mappedBytes entry.context.mapping (ptr + BitVec.ofNat 64 offset) 8)) := by
  obtain ⟨scope, ram, unmasked⟩ := grant
  obtain ⟨status, statusReg, mp⟩ := h.mstatus
  obtain ⟨mode, modeGrant⟩ := h.mode
  let addr := ptr + BitVec.ofNat 64 offset
  have access := registerWordRead src.index (readArg s src ptr read)
    (h.platform.transformLoad _ _ addr frame.1 unmasked) status mode
    ((frame.1 .mstatus (by simp [ScratchRegister])).symm.trans statusReg) mp
    ((frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans h.privilege)
    (h.platform.userMode _ _ mode frame.1 modeGrant)
    (h.platform.transport _ _ addr 8 _ frame.1 frame.2 scope ram) alignment
  have assertWidth : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, assertWidth, offsetEq]
  erw [access]
  simp only [run_bind]
  erw [show extend_value false (mappedBytes entry.context.mapping addr 8) =
    mappedBytes entry.context.mapping addr 8 from BitVec.signExtend_eq _]
  exact writeArg s dst _ ▸ rfl

inductive Test where
  | equal | different | below | atLeast
  deriving DecidableEq

def Test.op : Test → bop
  | .equal => .BEQ
  | .different => .BNE
  | .below => .BLTU
  | .atLeast => .BGEU

def Test.taken (a b : Address) : Test → Bool
  | .equal => decide (a = b)
  | .different => decide (a ≠ b)
  | .below => decide (a.toNat < b.toNat)
  | .atLeast => decide (b.toNat ≤ a.toNat)

theorem compare (s : RAMMachine) (imm : BitVec 13) (src rhs : Arg)
    (kind : Test) (pc a b : Address)
    (pcReg : s.regs.get? .PC = some pc)
    (first : src.read s = some a) (second : rhs.read s = some b)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1) :
    (execute_BTYPE imm rhs.index src.index kind.op).run s =
      .ok (.Retire_Success ())
        (if kind.taken a b then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s (pc + sign_extend (m := 64) imm) aligned compressed
  have cond : zopz0zI_u a b = decide (a.toNat < b.toNat) := by
    simp [zopz0zI_u, Sail.BitVec.toNatInt]
  have gte : zopz0zKzJ_u a b = decide (b.toNat ≤ a.toNat) := by
    simp only [zopz0zKzJ_u, Sail.BitVec.toNatInt]
    change decide ((b.toNat : Int) ≤ (a.toNat : Int)) = _
    apply Bool.eq_iff_iff.mpr
    simp
  have readPC : (LeanRV64D.readReg .PC).run s = .ok pc s := run_read s .PC pc pcReg
  cases kind with
  | equal =>
    by_cases eq : a = b <;>
      simp [Test.taken, Test.op, execute_BTYPE, run_bind, run_pure, readArg s src a first,
        readArg s rhs b second, readPC, jump, RETIRE_SUCCESS, eq]
  | different =>
    by_cases eq : a = b <;>
      simp [Test.taken, Test.op, execute_BTYPE, run_bind, run_pure, readArg s src a first,
        readArg s rhs b second, readPC, jump, RETIRE_SUCCESS, eq]
  | below =>
    by_cases lt : a.toNat < b.toNat <;>
      simp [Test.taken, Test.op, execute_BTYPE, run_bind, run_pure, readArg s src a first,
        readArg s rhs b second, readPC, jump, RETIRE_SUCCESS, cond, lt]
  | atLeast =>
    by_cases ge : b.toNat ≤ a.toNat <;>
      simp [Test.taken, Test.op, execute_BTYPE, run_bind, run_pure, readArg s src a first,
        readArg s rhs b second, readPC, jump, RETIRE_SUCCESS, gte, ge]

def branchAt (c : Context) (s : RAMMachine) (fall target : Nat) (taken : Bool) :=
  let fs := staged c s fall
  let ns := if taken then staged c fs target else fs
  put ns .PC (addressAt c (if taken then target else fall))

theorem branchAtSite {c : Context} {s : RAMMachine} {off : Nat} (start : AtSite c s off)
    (fall target : Nat) (taken : Bool) :
    AtSite c (branchAt c s fall target taken) (if taken then target else fall) := by
  have stage := stageFrame start fall
  cases taken
  · exact ⟨frame_trans stage (frame_put _ _ _ _ (by simp [ScratchRegister])), read_put _ _ _⟩
  · exact ⟨frame_trans stage (frame_trans (frame_put _ _ _ _ (by simp [ScratchRegister]))
      (frame_put _ _ _ _ (by simp [ScratchRegister]))), read_put _ _ _⟩

theorem branchRegister (c : Context) (s : RAMMachine) (fall target : Nat)
    (taken : Bool) (src : Arg) : src.read (branchAt c s fall target taken) = src.read s := by
  cases taken <;> simp [branchAt, staged, readArg_atPC, readArg_atNext]

theorem retireBranch {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    {s : RAMMachine} {row : InstructionSite} (listed : row ∈ instructionSites)
    (start : AtSite entry.context s row.offset) (ordinary : isReturn row.instruction = false)
    (target : Nat) (targetIn : target ∈ offsets) (imm : BitVec 13)
    (jump : addressAt entry.context row.offset + imm.signExtend 64 =
      addressAt entry.context target)
    (src rhs : Arg) (kind : Test) (a b : Address)
    (first : src.read s = some a) (second : rhs.read s = some b)
    (exec : expand row.instruction = .BTYPE (imm, rhs.index, src.index, kind.op)) :
    BeforeReturn s [observe s row.encoding.width row.instruction]
      (branchAt entry.context s (row.offset + row.encoding.width) target (kind.taken a b)) := by
  let fall := row.offset + row.encoding.width
  let st := staged entry.context s fall
  have stagedPC : st.regs.get? .PC = some (addressAt entry.context row.offset) := by
    change (put s .nextPC (addressAt entry.context fall)).regs.get? .PC = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact start.pc
  have rx : src.read st = some a := (readArg_atNext _ _ _).trans first
  have ry : rhs.read st = some b := (readArg_atNext _ _ _).trans second
  have aligned : Sail.BitVec.access
      (addressAt entry.context row.offset + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, jump]
    exact h.codeAligned _ targetIn
  have ran := compare st imm src rhs kind _ a b stagedPC rx ry
    (zca_of_frame (stageFrame start fall) h.misa) aligned
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, jump] at ran
  let after := if kind.taken a b then staged entry.context st target else st
  have nextPC : after.regs.get? .nextPC =
      some (addressAt entry.context (if kind.taken a b then target else fall)) := by
    cases z : kind.taken a b
    · simp only [after, z, Bool.false_eq_true, if_false]
      exact read_put s .nextPC (addressAt entry.context fall)
    · simp only [after, z, if_true]
      exact read_put st .nextPC (addressAt entry.context target)
  have retired := retire_decoded (s := s) (after := after) executeSite row.encoding.width row.instruction
    (addressAt entry.context row.offset)
    (addressAt entry.context (if kind.taken a b then target else fall)) start.pc
    (by rw [addressAt_add, executeSite, exec]; exact ran) nextPC
  exact .next (fetchSite h listed start.frame start.pc) ordinary retired (.nil _)

end Quic.Layout.RISCV64

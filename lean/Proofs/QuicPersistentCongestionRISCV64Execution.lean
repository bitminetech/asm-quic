import Expected.QuicPersistentCongestionRISCV64Baseline
import Proofs.QuicPersistentCongestionRISCV64Decode
import Proofs.QuicPersistentCongestionArithmetic
import Proofs.RISCV64StableRAM
import Proofs.RISCV64WordRAM

noncomputable section
namespace Quic.PersistentCongestion.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CCLost (Apart connectionSize relativeAddress TraceEvent)
open Sail.ConcurrencyInterfaceV1.PreSail

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

private theorem execute_store64 (s t : RAMMachine) (reg baseReg : BitVec 5) (imm : BitVec 12) (data : BitVec 64)
    (read : (rX_bits (r reg)).run s = .ok data s)
    (write : (vmem_write (r baseReg) (sign_extend (m := 64) imm) 8 data (.Store .Data) false false false).run s = .ok (.Ok true) t) :
    (execute_STORE imm (r reg) (r baseReg) 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = data := by
    change (data.extractLsb' 0 64).setWidth 64 = data
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  simp only [execute_STORE, run_bind, run_pure, width, read]
  erw [low, write]
  rfl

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

private theorem patchRegs (s : RAMMachine) (ptr value : Address) :
    (patchWord s ptr value).regs = s.regs := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide]

private theorem putMem (s : RAMMachine) (reg : Register) (value : RegisterType reg) :
    (put s reg value).mem = s.mem := rfl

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

private theorem alignedOffset (pointer : Address) (a : Nat) (p : pointer.toNat % 8 = 0)
    (off : a % 8 = 0) : (pointer + BitVec.ofNat 64 a).toNat % 8 = 0 := by
  simp [BitVec.toNat_add, Nat.mod_mod_of_dvd, show 8 ∣ 2 ^ 64 by decide, Nat.add_mod, p, off]

private theorem readMapped (c : Entry) {s : RAMMachine} (reg : regidx)
    (pointer immediate a : Address) (address : pointer + immediate = a)
    (which : ReadField c.conn c.span a)
    (aligned : a.toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.initial s)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg immediate 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.map a 8)) s := by
  obtain ⟨status, atStatus, mprv⟩ := c.mstatus
  obtain ⟨mode, entryMode⟩ := c.mode
  have atStatus' : s.regs.get? .mstatus = some status :=
    (frame.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus
  have user : s.regs.get? .cur_privilege = some .User :=
    (frame.1 .cur_privilege (by simp [ScratchRegister])).symm.trans c.privilege
  have ram := c.platform.transport _ _ _ _ _ frame.1 frame.2 (c.readScope a which) (c.readable a which)
  have unm := c.platform.transformLoad _ _ _ frame.1 (c.unmasked a which)
  rw [← address] at ram unm aligned
  have read := registerWordRead reg source unm status mode atStatus' mprv user
    (c.platform.userMode _ _ _ frame.1 entryMode) ram aligned
  rwa [address] at read

private theorem writeMapped (c : Entry) {s : RAMMachine} (reg : BitVec 5)
    (imm : BitVec 12) (off value : Address)
    (which : WriteField off)
    (address : c.conn + 0x8b8#64 + sign_extend (m := 64) imm = c.conn + off)
    (aligned : (c.conn + off).toNat % 8 = 0)
    (frame : ProtectedFrame c.footprint c.initial s)
    (pointer : s.regs.get? .x6 = some (c.conn + 0x8b8))
    (source : (rX_bits (r reg)).run s = .ok value s) :
    (execute_STORE imm (r reg) (r 6) 8).run s =
      .ok (.Retire_Success ()) (patchWord s (c.physical off) value) := by
  have rp : (rX_bits (r 6)).run s = .ok (c.conn + 0x8b8) s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 _ pointer]
  have lease := c.wordPlatform.transport c.initial s _ _ frame (c.writable off which)
  have unm := lease.unmasked
  have writes := virtualWordWrite lease aligned value
  rw [← address] at unm writes
  have access : (vmem_write (r 6) (sign_extend (m := 64) imm) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s (c.physical off) value) := by
    change (rX_bits (.Regidx 6#5)).run s = .ok (c.conn + 0x8b8) s at rp
    simp only [EStateM.run] at rp unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, rp, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  exact execute_store64 s _ _ 6 _ value source access

private def stage (e : Entry) (s : RAMMachine) (site width : Nat) : RAMMachine :=
  put s .nextPC (relativeAddress e.base site + BitVec.ofNat 64 width)

private def go (e : Entry) (s : RAMMachine) (site : Nat) : RAMMachine :=
  put s .PC (relativeAddress e.base site)

private structure Ready (e : Entry) (s : RAMMachine) (site : Nat) : Prop where
  frame : ProtectedFrame e.footprint e.initial s
  regs : ∀ reg, Preserved reg → s.regs.get? reg = e.initial.regs.get? reg
  pc : s.regs.get? .PC = some (relativeAddress e.base site)

private theorem ready_put {e : Entry} {s : RAMMachine} {i : Nat} (h : Ready e s i)
    (reg : Register) (word : RegisterType reg) (scratch : ScratchRegister reg) (changed : ¬ Preserved reg)
    (notPC : reg ≠ .PC) : Ready e (put s reg word) i := by
  refine ⟨frame_trans h.frame (frame_put _ _ _ _ scratch), ?_, ?_⟩
  · intro q hq
    rw [read_put_other _ _ _ _ (fun eq => changed (Eq.mp (congrArg Preserved eq) hq))]
    exact h.regs q hq
  · rw [read_put_other _ _ _ _ (Ne.symm notPC)]
    exact h.pc

private theorem ready_stage {e : Entry} {s : RAMMachine} {i : Nat}
    (h : Ready e s i) (width : Nat) : Ready e (stage e s i width) i :=
  ready_put h .nextPC _ (by simp [ScratchRegister]) (by simp [Preserved]) (by decide)

private theorem ready_go {e : Entry} {s : RAMMachine} {i : Nat}
    (h : Ready e s i) (dst : Nat) : Ready e (go e s dst) dst := by
  refine ⟨frame_trans h.frame (frame_put _ _ _ _ (by simp [ScratchRegister])), ?_, read_put _ _ _⟩
  intro q hq
  unfold go
  rw [read_put_other _ _ _ _ hq.1]
  exact h.regs q hq

private theorem ready_store {e : Entry} {s : RAMMachine} {i : Nat}
    (h : Ready e s i) (off value : Word) (which : WriteField off) :
    Ready e (patchWord s (e.physical off) value) i := by
  refine ⟨frame_trans h.frame (frame_patchWord _ _ _ _ (e.physicalSeparate off which)), ?_, ?_⟩
  · intro q qh
    rw [patchRegs]
    exact h.regs q qh
  · rw [patchRegs]
    exact h.pc

private theorem next_straight (e : Entry) (s : RAMMachine) (site width : Nat) :
    (stage e s site width).regs.get? .nextPC = some (relativeAddress e.base (site+width)) := by
  rw [stage, read_put, relativeAdvance]

private theorem compressed_on (e : Entry) {s : RAMMachine} (f : ProtectedFrame e.footprint e.initial s) :
    (currentlyEnabled .Ext_Zca).run s = .ok true s :=
  zca_of_frame f e.misa

private theorem landing_off (e : Entry) {s : RAMMachine} (f : ProtectedFrame e.footprint e.initial s) :
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_disabled_of_frame f e.misa e.supervisor e.machine e.privilege

private theorem fetch_at (e : Entry) {s : RAMMachine} (site : Nat) (member : site ∈ offsets)
    (h : Ready e s site) :
    (fetch ()).run s = .ok (if isRVC (halfword site) then .F_RVC (halfword site)
      else .F_Base (halfword (site+2) ++ halfword site)) s := by
  obtain ⟨word, low, upper⟩ := e.codeScope site member
  exact fetch_from_initial_frame e.platform h.frame _ _ _ word low upper
    (e.code site member) e.misa h.pc (e.codeAligned site member)

private def Remaining (e : Entry) (s : RAMMachine) (budget : Nat) (path : List Nat) : Prop :=
  ∃ t, Fetched e.base s (path.map (eventAt .rv (addresses e))) t ∧ t.mem = referenceMemory e ∧
    NormalReturn e t ∧ path.length ≤ budget

private theorem lift_fetch {e : Entry} {s t : RAMMachine} {site budget : Nat} {path : List Nat}
    (observe : observeAt e.base s = some (eventAt .rv (addresses e) site))
    (retire : (retireFetched executeSite).run s = .ok true t)
    (next : Remaining e t budget path) : Remaining e s (budget+1) (site :: path) := by
  obtain ⟨last, steps, memory, returned, bound⟩ := next
  exact ⟨last, Fetched.next observe retire steps, memory, returned, Nat.succ_le_succ bound⟩

private theorem replay_short {e : Entry} {s after : RAMMachine} {site budget : Nat} {path : List Nat}
    {op : instruction} {word : BitVec 16} {target : Address}
    (ready : Ready e s site) (row : (site,.short word,op) ∈ instructions)
    (bytes : halfword site = word) (kind : isRVC (halfword site) = true)
    (observe : observeAt e.base s = some (eventAt .rv (addresses e) site))
    (execute : (executeSite op).run (stage e s site 2) = .ok (.Retire_Success ()) after)
    (pc : after.regs.get? .nextPC = some target)
    (tail : Remaining e (put after .PC target) budget path) : Remaining e s (budget+1) (site :: path) := by
  have member : site ∈ offsets := List.mem_map.mpr ⟨_, row, rfl⟩
  have fetched := fetch_at e site member ready
  have decoded := image_decodes s (compressed_on e ready.frame) (landing_off e ready.frame) _ row
  rw [if_pos kind, bytes] at fetched
  unfold decodeAt at decoded
  rw [if_pos kind, bytes] at decoded
  apply lift_fetch observe _ tail
  exact retire_compressed executeSite word op _ _ ready.pc fetched decoded execute pc

private theorem replay_wide {e : Entry} {s after : RAMMachine} {site budget : Nat} {path : List Nat}
    {op : instruction} {word : BitVec 32} {target : Address}
    (ready : Ready e s site) (row : (site,.wide word,op) ∈ instructions)
    (bytes : ((halfword (site+2) ++ halfword site) : BitVec 32) = word) (kind : isRVC (halfword site) = false)
    (observe : observeAt e.base s = some (eventAt .rv (addresses e) site))
    (execute : (executeSite op).run (stage e s site 4) = .ok (.Retire_Success ()) after)
    (pc : after.regs.get? .nextPC = some target)
    (tail : Remaining e (put after .PC target) budget path) : Remaining e s (budget+1) (site :: path) := by
  have member : site ∈ offsets := List.mem_map.mpr ⟨_, row, rfl⟩
  have fetched := fetch_at e site member ready
  have decoded := image_decodes s (compressed_on e ready.frame) (landing_off e ready.frame) _ row
  have notShort : ¬ isRVC (halfword site) = true := by simp [kind]
  rw [if_neg notShort] at fetched
  have fetched' := fetched.trans (congrArg (fun v => EStateM.Result.ok (FetchResult.F_Base v) s) bytes)
  unfold decodeAt at decoded
  rw [if_neg notShort, bytes] at decoded
  apply lift_fetch observe _ tail
  exact retire_base executeSite word op _ _ ready.pc fetched' decoded execute pc

private theorem pure_event {e : Entry} {s : RAMMachine} {site : Nat} (h : Ready e s site)
    (pureSite : site % 2^64 ∉ ([8,40,60,88,104,114,118,122] : List Nat)) :
    observeAt e.base s = some (relativeAddress e.base site, none, none) := by
  simp only [observeAt, h.pc, bind, Option.bind, relativeDelta]
  split <;> simp_all

private inductive GPR
  | t0 | t1 | t2 | a0 | a1
  deriving DecidableEq

private def GPR.index : GPR → regidx
  | .t0 => r 5
  | .t1 => r 6
  | .t2 => r 7
  | .a0 => r 10
  | .a1 => r 11

private def GPR.reg : GPR → Register
  | .t0 => .x5
  | .t1 => .x6
  | .t2 => .x7
  | .a0 => .x10
  | .a1 => .x11

private theorem GPR.type_word (g : GPR) : RegisterType g.reg = Word := by
  cases g <;> rfl

private def GPR.value (g : GPR) (v : Word) : RegisterType g.reg :=
  cast g.type_word.symm v

private theorem read_gpr (s : RAMMachine) (g : GPR) (v : Word)
    (h : s.regs.get? g.reg = some (g.value v)) : (rX_bits g.index).run s = .ok v s := by
  cases g <;>
    simp [GPR.index, GPR.reg, GPR.value, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] at *
  all_goals exact run_read _ _ _ h

private theorem write_gpr (s : RAMMachine) (g : GPR) (v : Word) :
    (wX_bits g.index v).run s = .ok () (put s g.reg (g.value v)) := by
  cases g <;> rfl

private theorem execute_addi (s : RAMMachine) (src dst : GPR) (imm : BitVec 12) (v : Word)
    (h : s.regs.get? src.reg = some (src.value v)) :
    (execute_ITYPE imm src.index dst.index .ADDI).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.value (v + sign_extend (m := 64) imm))) := by
  have read := read_gpr s src v h
  simp only [execute_ITYPE, run_bind, read, run_pure, write_gpr, RETIRE_SUCCESS]
  try rfl

private theorem execute_const (s : RAMMachine) (dst : GPR) (imm : BitVec 12) :
    (execute_ITYPE imm (r 0) dst.index .ADDI).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.value (sign_extend (m := 64) imm))) := by
  have value : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_ITYPE, run_bind, value, run_pure, write_gpr, RETIRE_SUCCESS]
  try simp [BitVec.zero_add]

private theorem execute_add (s : RAMMachine) (lhs rhs dst : GPR) (a b : Word)
    (left : s.regs.get? lhs.reg = some (lhs.value a)) (right : s.regs.get? rhs.reg = some (rhs.value b)) :
    (execute_RTYPE rhs.index lhs.index dst.index .ADD).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.value (a + b))) := by
  simp only [execute_RTYPE, run_bind, read_gpr _ _ _ left, read_gpr _ _ _ right, run_pure,
    write_gpr, RETIRE_SUCCESS]

private theorem execute_mv (s : RAMMachine) (src dst : GPR) (v : Word)
    (h : s.regs.get? src.reg = some (src.value v)) :
    (execute_RTYPE src.index (r 0) dst.index .ADD).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.value v)) := by
  have zero : (rX_bits (r 0)).run s = .ok 0 s := rfl
  simp only [execute_RTYPE, run_bind, run_pure, zero, read_gpr _ _ _ h]
  rw [show (0 : Word) + v = v from BitVec.zero_add v, write_gpr]
  rfl

private theorem execute_lui (s : RAMMachine) (dst : GPR) :
    (execute_UTYPE 1 dst.index .LUI).run s = .ok (.Retire_Success ()) (put s dst.reg (dst.value 4096)) := by
  cases dst <;> rfl

private theorem execute_srli (s : RAMMachine) (src dst : GPR) (v : Word)
    (h : s.regs.get? src.reg = some (src.value v)) :
    (execute_SHIFTIOP 62 src.index dst.index .SRLI).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.value (v >>> 62))) := by
  simp only [execute_SHIFTIOP, run_bind, read_gpr _ _ _ h, run_pure, write_gpr, RETIRE_SUCCESS]
  rfl

private theorem execute_slli (s : RAMMachine) (src dst : GPR) (v : Word)
    (h : s.regs.get? src.reg = some (src.value v)) :
    (execute_SHIFTIOP 2 src.index dst.index .SLLI).run s =
      .ok (.Retire_Success ()) (put s dst.reg (dst.value (v <<< 2))) := by
  simp only [execute_SHIFTIOP, run_bind, read_gpr _ _ _ h, run_pure, write_gpr, RETIRE_SUCCESS]
  rfl

private def afterPut (e : Entry) (s : RAMMachine) (site width : Nat) (g : GPR) (v : Word) : RAMMachine :=
  go e (put (stage e s site width) g.reg (g.value v)) (site+width)

private theorem ready_after_put {e : Entry} {s : RAMMachine} {site : Nat}
    (ready : Ready e s site) (width : Nat) (g : GPR) (writable : g ≠ .a1) (v : Word) :
    Ready e (afterPut e s site width g v) (site+width) :=
  ready_go (ready_put (ready_stage ready width) g.reg (g.value v)
    (by cases g <;> simp [GPR.reg, ScratchRegister])
    (by cases g <;> simp_all [GPR.reg, Preserved])
    (by cases g <;> decide)) _

private theorem stage_read (e : Entry) (s : RAMMachine) (site width : Nat) (g : GPR) :
    (stage e s site width).regs.get? g.reg = s.regs.get? g.reg :=
  read_put_other _ _ _ _ (by cases g <;> decide)

private theorem read_after_same (e : Entry) (s : RAMMachine) (site width : Nat) (g : GPR) (v : Word) :
    (afterPut e s site width g v).regs.get? g.reg = some (g.value v) := by
  unfold afterPut go
  rw [read_put_other _ _ _ _ (by cases g <;> decide), read_put]

private theorem read_after_other (e : Entry) (s : RAMMachine) (site width : Nat)
    (g h : GPR) (v : Word) (ne : h ≠ g) :
    (afterPut e s site width g v).regs.get? h.reg = s.regs.get? h.reg := by
  unfold afterPut go
  have distinct : h.reg ≠ g.reg := by cases g <;> cases h <;> first | contradiction | decide
  rw [read_put_other _ _ _ _ (by cases h <;> decide), read_put_other _ _ _ _ distinct, stage_read]

private theorem addi_value {s : RAMMachine} {g dst : GPR} (imm : BitVec 12) (v value : Word)
    (h : s.regs.get? g.reg = some (g.value v)) (result : v + sign_extend (m := 64) imm = value) :
    (execute_ITYPE imm g.index dst.index .ADDI).run s = .ok (.Retire_Success ()) (put s dst.reg (dst.value value)) := by
  rw [execute_addi _ _ _ _ _ h, result]

private theorem add_value {s : RAMMachine} {g h dst : GPR} (u v value : Word)
    (left : s.regs.get? g.reg = some (g.value u)) (right : s.regs.get? h.reg = some (h.value v)) (result : u+v = value) :
    (execute_RTYPE h.index g.index dst.index .ADD).run s = .ok (.Retire_Success ()) (put s dst.reg (dst.value value)) := by
  rw [execute_add _ _ _ _ _ _ left right, result]

private theorem short_put {e : Entry} {s : RAMMachine} {site budget : Nat} {path : List Nat}
    {op : instruction} {word : BitVec 16}
    (ready : Ready e s site) (row : (site,.short word,op) ∈ instructions)
    (bytes : halfword site = word) (kind : isRVC (halfword site) = true)
    (observe : observeAt e.base s = some (eventAt .rv (addresses e) site)) (g : GPR) (v : Word)
    (execute : (executeSite op).run (stage e s site 2) =
      .ok (.Retire_Success ()) (put (stage e s site 2) g.reg (g.value v)))
    (tail : Remaining e (afterPut e s site 2 g v) budget path) : Remaining e s (budget+1) (site :: path) := by
  apply replay_short ready row bytes kind observe execute _ tail
  rw [read_put_other _ _ _ _ (by cases g <;> decide), next_straight]

private theorem wide_put {e : Entry} {s : RAMMachine} {site budget : Nat} {path : List Nat}
    {op : instruction} {word : BitVec 32}
    (ready : Ready e s site) (row : (site,.wide word,op) ∈ instructions)
    (bytes : ((halfword (site+2) ++ halfword site) : BitVec 32) = word)
    (kind : isRVC (halfword site) = false)
    (observe : observeAt e.base s = some (eventAt .rv (addresses e) site)) (g : GPR) (v : Word)
    (execute : (executeSite op).run (stage e s site 4) =
      .ok (.Retire_Success ()) (put (stage e s site 4) g.reg (g.value v)))
    (tail : Remaining e (afterPut e s site 4 g v) budget path) : Remaining e s (budget+1) (site :: path) := by
  apply replay_wide ready row bytes kind observe execute _ tail
  rw [read_put_other _ _ _ _ (by cases g <;> decide), next_straight]

private def afterBranch (e : Entry) (s : RAMMachine) (site target : Nat) (taken : Bool) : RAMMachine :=
  if taken then go e (put (stage e s site 4) .nextPC (relativeAddress e.base target)) target
  else go e (stage e s site 4) (site+4)

private theorem ready_branch {e : Entry} {s : RAMMachine} {site : Nat}
    (ready : Ready e s site) (target : Nat) (taken : Bool) :
    Ready e (afterBranch e s site target taken) (if taken then target else site+4) := by
  cases taken
  · exact ready_go (ready_stage ready 4) _
  · exact ready_go (ready_put (ready_stage ready 4) .nextPC _ (by simp [ScratchRegister])
      (by simp [Preserved]) (by decide)) _

private theorem read_after_branch (e : Entry) (s : RAMMachine) (site dest : Nat) (taken : Bool)
    (g : GPR) : (afterBranch e s site dest taken).regs.get? g.reg = s.regs.get? g.reg := by
  have hpc : g.reg ≠ .PC := by cases g <;> decide
  have hnext : g.reg ≠ .nextPC := by cases g <;> decide
  cases taken <;>
    simp only [afterBranch, Bool.false_eq_true, if_false, if_true, go,
      read_put_other _ .PC _ _ hpc, read_put_other _ .nextPC _ _ hnext, stage_read]

private theorem wide_branch {e : Entry} {s : RAMMachine} {site target budget : Nat} {path : List Nat}
    {word : BitVec 32} {imm : BitVec 13} {rhs lhs : regidx} {op : bop}
    (ready : Ready e s site)
    (row : (site,.wide word,.BTYPE (imm,rhs,lhs,op)) ∈ instructions)
    (bytes : ((halfword (site+2) ++ halfword site) : BitVec 32) = word)
    (kind : isRVC (halfword site) = false)
    (destination : relativeAddress e.base site + sign_extend (m := 64) imm = relativeAddress e.base target)
    (aligned : Sail.BitVec.access (relativeAddress e.base target) 0 = 0#1)
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BNE)
    {lValue rValue : Word} {taken : Bool}
    (left : (rX_bits lhs).run (stage e s site 4) = .ok lValue (stage e s site 4))
    (right : (rX_bits rhs).run (stage e s site 4) = .ok rValue (stage e s site 4))
    (decision : branchCond lValue rValue op = taken)
    (pureSite : site % 2^64 ∉ ([8,40,60,88,104,114,118,122] : List Nat))
    (tail : Remaining e (afterBranch e s site target taken) budget path)
    (canonical : eventAt .rv (addresses e) site = (relativeAddress e.base site, none, none) := by rfl) :
    Remaining e s (budget+1) (site :: path) := by
  have armed := ready_stage ready 4
  have handler := executeBranch (stage e s site 4) _ imm lhs rhs _ _ armed.pc left right
    (by rwa [destination]) (compressed_on e armed.frame) op
    (by rcases supported with h | h | h <;> simp [h])
  rw [destination, decision] at handler
  have exactHandler : (executeSite (.BTYPE (imm,rhs,lhs,op))).run (stage e s site 4) =
      .ok (.Retire_Success ())
        (if taken then put (stage e s site 4) .nextPC (relativeAddress e.base target) else stage e s site 4) := by
    rcases supported with h | h | h <;> subst op <;> exact handler
  cases taken
  · refine replay_wide ready row bytes kind (by rw [canonical]; exact pure_event ready pureSite) exactHandler
      (next_straight e s site 4) tail
  · refine replay_wide ready row bytes kind (by rw [canonical]; exact pure_event ready pureSite) exactHandler
      (read_put _ _ _) tail

private theorem branch_address (base : Word) (site target : Nat) (imm : BitVec 13)
    (same : BitVec.ofNat 64 site + sign_extend (m := 64) imm = BitVec.ofNat 64 target) :
    relativeAddress base site + sign_extend (m := 64) imm = relativeAddress base target := by
  unfold relativeAddress
  rw [BitVec.add_assoc, same]

private theorem mapped_load {e : Entry} {s : RAMMachine} {site : Nat}
    (ready : Ready e s site) (src dst : GPR) (imm : BitVec 12) (ptr addr : Word)
    (source : s.regs.get? src.reg = some (src.value ptr))
    (address : ptr + sign_extend (m := 64) imm = addr)
    (which : ReadField e.conn e.span addr) (aligned : addr.toNat % 8 = 0) :
    (execute_LOAD imm src.index dst.index false 8).run (stage e s site 4) =
      .ok (.Retire_Success ()) (put (stage e s site 4) dst.reg (dst.value (mappedBytes e.map addr 8))) := by
  apply executeLoad _ _ src.index dst.index imm _
  · exact readMapped e src.index ptr _ addr address which aligned (ready_stage ready 4).frame
      (read_gpr _ src ptr (by rwa [stage_read]))
  · exact write_gpr _ _ _

private theorem read_mem_event {e : Entry} {s : RAMMachine} {site : Nat}
    (h : Ready e s site) (which : site = 8 ∨ site = 40 ∨ site = 60)
    {a : Word} (ptr : s.regs.get? .x6 = some a) :
    observeAt e.base s = some (relativeAddress e.base site, some (a,8), none) := by
  rcases which with equal | equal | equal <;> subst site <;>
    simp only [observeAt, h.pc, bind, Option.bind, relativeDelta, ptr]
    <;> rfl

private theorem span_mem_event {e : Entry} {s : RAMMachine} (h : Ready e s 88)
    (ptr : s.regs.get? .x11 = some e.span) :
    observeAt e.base s = some (relativeAddress e.base 88, some (e.span,8), none) := by
  simp only [observeAt, h.pc, bind, Option.bind, relativeDelta, ptr]
    <;> rfl

private theorem latest_mem_event {e : Entry} {s : RAMMachine} (h : Ready e s 104)
    {a : Word} (ptr : s.regs.get? .x6 = some a) :
    observeAt e.base s = some (relativeAddress e.base 104, some (a+24,8), none) := by
  simp only [observeAt, h.pc, bind, Option.bind, relativeDelta, ptr]
    <;> rfl

private def afterStore (e : Entry) (s : RAMMachine) (site : Nat) (off value : Word) : RAMMachine :=
  go e (patchWord (stage e s site 4) (e.physical off) value) (site+4)

private theorem ready_after_store {e : Entry} {s : RAMMachine} {site : Nat}
    (ready : Ready e s site) (off value : Word) (which : WriteField off) :
    Ready e (afterStore e s site off value) (site+4) :=
  ready_go (ready_store (ready_stage ready 4) off value which) _

private theorem read_after_store (e : Entry) (s : RAMMachine) (site : Nat) (off value : Word)
    (g : GPR) : (afterStore e s site off value).regs.get? g.reg = s.regs.get? g.reg := by
  unfold afterStore go
  rw [read_put_other _ _ _ _ (by cases g <;> decide), patchRegs, stage_read]

private theorem wide_store {e : Entry} {s : RAMMachine} {site budget : Nat} {path : List Nat}
    {word : BitVec 32} {imm : BitVec 12} {reg : BitVec 5}
    (ready : Ready e s site)
    (row : (site,.wide word,.STORE (imm,r reg,r 6,8)) ∈ instructions)
    (bytes : ((halfword (site+2) ++ halfword site) : BitVec 32) = word)
    (kind : isRVC (halfword site) = false)
    (observe : observeAt e.base s = some (eventAt .rv (addresses e) site))
    (off v : Word) (which : WriteField off)
    (address : e.conn + 0x8b8#64 + sign_extend (m := 64) imm = e.conn + off)
    (aligned : (e.conn+off).toNat % 8 = 0)
    (pointer : s.regs.get? .x6 = some (e.conn+0x8b8))
    (source : (rX_bits (r reg)).run (stage e s site 4) = .ok v (stage e s site 4))
    (tail : Remaining e (afterStore e s site off v) budget path) : Remaining e s (budget+1) (site :: path) := by
  have handler := writeMapped e reg imm off v which address aligned (ready_stage ready 4).frame
    (show (stage e s site 4).regs.get? .x6 = _ by
      rw [stage, read_put_other _ _ _ _ (by decide)]
      exact pointer) source
  apply replay_wide ready row bytes kind observe handler _ tail
  rw [patchRegs, next_straight]

private theorem mem_after_store (e : Entry) (s : RAMMachine) (site : Nat) (off value : Word) :
    (afterStore e s site off value).mem = (patchWord s (e.physical off) value).mem := by
  exact patchMemCongr _ _ rfl

private theorem mem_after_branch (e : Entry) (s : RAMMachine) (site target : Nat) (taken : Bool) :
    (afterBranch e s site target taken).mem = s.mem := by
  cases taken <;> rfl

private theorem finish {e : Entry} {s : RAMMachine} (ready : Ready e s 126)
    (mem : s.mem = referenceMemory e) (budget : Nat) : Remaining e s (budget+2) [126,128] := by
  let next := afterPut e s 126 2 .a0 0
  have rNext : Ready e next 128 := ready_after_put ready 2 .a0 (by decide) 0
  refine short_put ready (word := 0x4501) (op := .C_LI (0,r 10)) (by simp [instructions])
    (by decide) (by decide) (pure_event ready (by decide)) .a0 0
    (execute_const _ .a0 0) ?_
  change Remaining e next (budget+1) _
  let epilogue := stage e next 128 2
  have ep := ready_stage rNext 2
  have link : epilogue.regs.get? .x1 = some e.target := by
    rw [ep.regs _ (by simp [Preserved])]
    exact e.ra
  have execute : (executeSite (.C_JR (r 1))).run epilogue =
      .ok (.Retire_Success ()) (put epilogue .nextPC e.target) :=
    run_link_return epilogue e.target _ link (read_put _ _ _) e.alignedTarget
      (compressed_on e ep.frame) (landing_off e ep.frame)
  refine replay_short rNext (word := 0x8082) (op := .C_JR (r 1)) (by simp [instructions])
    (by decide) (by decide) (pure_event rNext (by decide)) execute (read_put _ _ _) ?_
  let last := put (put epilogue .nextPC e.target) .PC e.target
  refine ⟨last, Fetched.done _, mem, ?_, Nat.zero_le _⟩
  refine ⟨read_put _ _ _, ?_, ?_⟩
  · change last.regs.get? .x10 = some 0
    unfold last epilogue stage
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact read_after_same e s 126 2 .a0 0
  · intro reg keep
    unfold last
    rw [read_put_other _ _ _ _ keep.1, read_put_other _ _ _ _ keep.2.1]
    exact ep.regs reg keep

private theorem unchanged (e : Entry)
    (rejects : decide ((before e).duration < (spanValue e).toNat) = false) :
    e.initial.mem = referenceMemory e := by
  simp [referenceMemory, decide_eq_false_iff_not.mp rejects]

private theorem widen {e : Entry} {s : RAMMachine} {a b : Nat} {path : List Nat}
    (h : Remaining e s a path) (le : a ≤ b) : Remaining e s b path := by
  obtain ⟨t, run, mem, ret, len⟩ := h
  exact ⟨t,run,mem,ret,Nat.le_trans len le⟩

private theorem finish_rejected {e : Entry} {s : RAMMachine} {i : Nat}
    (h : Ready e s i) (mem : s.mem = e.initial.mem)
    (rejects : decide ((before e).duration < (spanValue e).toNat) = false) (budget : Nat) :
    Remaining e (afterBranch e s i 126 true) (budget+2) [126,128] :=
  finish (ready_branch h 126 true) ((mem_after_branch e s i 126 true).trans
    (mem.trans (unchanged e rejects))) budget

private def laterSites (e : Entry) (jitter : Word) : List Nat :=
  let smooth := (before e).smoothedRTT
  let delay := (before e).maxAckDelay
  let subtotal := jitter + smooth
  let pto := subtotal + delay
  let twice := pto + pto
  let elapsed := twice + pto
  [32,34,38,40,44,48] ++
    (if !decide (unsignedOverflow jitter smooth) then [52,54,58,60,64,68] ++
      (if !decide (unsignedOverflow subtotal delay) then [72,76] ++
        (if !decide (unsignedOverflow pto pto) then [80,84] ++
          (if !decide (unsignedOverflow twice pto) then [88,92] ++
            (if elapsed.toNat < (spanValue e).toNat then [96,98,102,104,108,110,114,118,122] else [])
          else [])
        else [])
      else [])
    else []) ++ [126,128]

private theorem rest (e : Entry) (s32 : RAMMachine)
    (h32 : Ready e s32 32) (memory : s32.mem = e.initial.mem)
    (jitter : Word) (t0_32 : s32.regs.get? GPR.t0.reg = some (GPR.t0.value jitter))
    (a0_32 : s32.regs.get? GPR.a0.reg = some (GPR.a0.value e.conn))
    (a1_32 : s32.regs.get? GPR.a1.reg = some (GPR.a1.value e.span))
    (checked : (if carry jitter (before e).smoothedRTT then false else
      let subtotal := jitter + (before e).smoothedRTT
      if carry subtotal (before e).maxAckDelay then false else
      let pto := subtotal + (before e).maxAckDelay
      if carry pto pto then false else
      let twice := pto + pto
      if carry twice pto then false else
        decide ((twice+pto).toNat < (spanValue e).toNat)) =
      decide ((before e).duration < (spanValue e).toNat)) : Remaining e s32 29 (laterSites e jitter) := by
  let smooth := (before e).smoothedRTT
  let delay := (before e).maxAckDelay
  let subtotal := jitter + smooth
  let pto := subtotal + delay
  let twice := pto + pto
  let elapsed := twice + pto
  let span := spanValue e
  let latest := (before e).latestRTT
  change Remaining e s32 29 ([32,34,38,40,44,48] ++
    (if !decide (unsignedOverflow jitter smooth) then [52,54,58,60,64,68] ++
      (if !decide (unsignedOverflow subtotal delay) then [72,76] ++
        (if !decide (unsignedOverflow pto pto) then [80,84] ++
          (if !decide (unsignedOverflow twice pto) then [88,92] ++
            (if elapsed.toNat < (spanValue e).toNat then [96,98,102,104,108,110,114,118,122] else [])
          else [])
        else [])
      else [])
    else []) ++ [126,128])
  change (if carry jitter smooth then false else if carry subtotal delay then false else
    if carry pto pto then false else if carry twice pto then false else
      decide (elapsed.toNat < span.toNat)) = _ at checked
  refine short_put h32 (word := 0x6305) (op := .C_LUI (1,r 6)) (by simp [instructions])
    (by decide) (by decide) (pure_event h32 (by decide)) .t1 (4096)
    (execute_lui _ .t1) ?_
  let s34 := afterPut e s32 32 2 .t1 (4096)
  change Remaining e s34 28 _
  have h34 : Ready e s34 34 := ready_after_put h32 2 .t1 (by decide) (4096)
  have t1_34 : s34.regs.get? GPR.t1.reg = some (GPR.t1.value (4096)) :=
    read_after_same e s32 32 2 .t1 (4096)
  have t0_34 : s34.regs.get? GPR.t0.reg = some (GPR.t0.value (jitter)) := by
    rw [show s34.regs.get? GPR.t0.reg = s32.regs.get? GPR.t0.reg from read_after_other e s32 32 2 .t1 .t0 (4096) (by decide)]
    exact t0_32
  have a0_34 : s34.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s34.regs.get? GPR.a0.reg = s32.regs.get? GPR.a0.reg from read_after_other e s32 32 2 .t1 .a0 (4096) (by decide)]
    exact a0_32
  have a1_34 : s34.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s34.regs.get? GPR.a1.reg = s32.regs.get? GPR.a1.reg from read_after_other e s32 32 2 .t1 .a1 (4096) (by decide)]
    exact a1_32
  refine wide_put h34 (word := 0x8e030313) (op := .ITYPE (0x8e0,r 6,r 6,.ADDI)) (by simp [instructions])
    (by decide) (by decide) (pure_event h34 (by decide)) .t1 (0x8e0)
    (addi_value (dst := .t1) 0x8e0 (4096) (0x8e0) (show (stage e s34 34 4).regs.get? GPR.t1.reg = some (GPR.t1.value (4096)) by rw [stage_read]; exact t1_34) (by decide)) ?_
  let s38 := afterPut e s34 34 4 .t1 (0x8e0)
  change Remaining e s38 27 _
  have h38 : Ready e s38 38 := ready_after_put h34 4 .t1 (by decide) (0x8e0)
  have t1_38 : s38.regs.get? GPR.t1.reg = some (GPR.t1.value (0x8e0)) :=
    read_after_same e s34 34 4 .t1 (0x8e0)
  have t0_38 : s38.regs.get? GPR.t0.reg = some (GPR.t0.value (jitter)) := by
    rw [show s38.regs.get? GPR.t0.reg = s34.regs.get? GPR.t0.reg from read_after_other e s34 34 4 .t1 .t0 (0x8e0) (by decide)]
    exact t0_34
  have a0_38 : s38.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s38.regs.get? GPR.a0.reg = s34.regs.get? GPR.a0.reg from read_after_other e s34 34 4 .t1 .a0 (0x8e0) (by decide)]
    exact a0_34
  have a1_38 : s38.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s38.regs.get? GPR.a1.reg = s34.regs.get? GPR.a1.reg from read_after_other e s34 34 4 .t1 .a1 (0x8e0) (by decide)]
    exact a1_34
  refine short_put h38 (word := 0x932a) (op := .C_ADD (r 6,r 10)) (by simp [instructions])
    (by decide) (by decide) (pure_event h38 (by decide)) .t1 (e.conn+0x8e0)
    (add_value (dst := .t1) (0x8e0) (e.conn) (e.conn+0x8e0) (show (stage e s38 38 2).regs.get? GPR.t1.reg = some (GPR.t1.value (0x8e0)) by rw [stage_read]; exact t1_38) (show (stage e s38 38 2).regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) by rw [stage_read]; exact a0_38) (BitVec.add_comm _ _)) ?_
  let s40 := afterPut e s38 38 2 .t1 (e.conn+0x8e0)
  change Remaining e s40 26 _
  have h40 : Ready e s40 40 := ready_after_put h38 2 .t1 (by decide) (e.conn+0x8e0)
  have t1_40 : s40.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x8e0)) :=
    read_after_same e s38 38 2 .t1 (e.conn+0x8e0)
  have t0_40 : s40.regs.get? GPR.t0.reg = some (GPR.t0.value (jitter)) := by
    rw [show s40.regs.get? GPR.t0.reg = s38.regs.get? GPR.t0.reg from read_after_other e s38 38 2 .t1 .t0 (e.conn+0x8e0) (by decide)]
    exact t0_38
  have a0_40 : s40.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s40.regs.get? GPR.a0.reg = s38.regs.get? GPR.a0.reg from read_after_other e s38 38 2 .t1 .a0 (e.conn+0x8e0) (by decide)]
    exact a0_38
  have a1_40 : s40.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s40.regs.get? GPR.a1.reg = s38.regs.get? GPR.a1.reg from read_after_other e s38 38 2 .t1 .a1 (e.conn+0x8e0) (by decide)]
    exact a1_38
  refine wide_put h40 (word := 0x00033303) (op := .LOAD (0,r 6,r 6,false,8)) (by simp [instructions])
    (by decide) (by decide) (read_mem_event h40 (by simp) t1_40) .t1 (smooth)
    (mapped_load h40 .t1 .t1 0 (e.conn+0x8e0) (e.conn + 0x8e0) t1_40 (BitVec.add_zero _) (by simp [ReadField]) (alignedOffset e.conn 0x8e0 e.stateExtent.1 (by decide))) ?_
  let s44 := afterPut e s40 40 4 .t1 (smooth)
  change Remaining e s44 25 _
  have h44 : Ready e s44 44 := ready_after_put h40 4 .t1 (by decide) (smooth)
  have t1_44 : s44.regs.get? GPR.t1.reg = some (GPR.t1.value (smooth)) :=
    read_after_same e s40 40 4 .t1 (smooth)
  have t0_44 : s44.regs.get? GPR.t0.reg = some (GPR.t0.value (jitter)) := by
    rw [show s44.regs.get? GPR.t0.reg = s40.regs.get? GPR.t0.reg from read_after_other e s40 40 4 .t1 .t0 (smooth) (by decide)]
    exact t0_40
  have a0_44 : s44.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s44.regs.get? GPR.a0.reg = s40.regs.get? GPR.a0.reg from read_after_other e s40 40 4 .t1 .a0 (smooth) (by decide)]
    exact a0_40
  have a1_44 : s44.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s44.regs.get? GPR.a1.reg = s40.regs.get? GPR.a1.reg from read_after_other e s40 40 4 .t1 .a1 (smooth) (by decide)]
    exact a1_40
  refine wide_put h44 (word := 0x006283b3) (op := .RTYPE (r 6,r 5,r 7,.ADD)) (by simp [instructions])
    (by decide) (by decide) (pure_event h44 (by decide)) .t2 (subtotal)
    (add_value (dst := .t2) (jitter) (smooth) (subtotal) (show (stage e s44 44 4).regs.get? GPR.t0.reg = some (GPR.t0.value (jitter)) by rw [stage_read]; exact t0_44) (show (stage e s44 44 4).regs.get? GPR.t1.reg = some (GPR.t1.value (smooth)) by rw [stage_read]; exact t1_44) (rfl)) ?_
  let s48 := afterPut e s44 44 4 .t2 (subtotal)
  change Remaining e s48 24 _
  have h48 : Ready e s48 48 := ready_after_put h44 4 .t2 (by decide) (subtotal)
  have t2_48 : s48.regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) :=
    read_after_same e s44 44 4 .t2 (subtotal)
  have t0_48 : s48.regs.get? GPR.t0.reg = some (GPR.t0.value (jitter)) := by
    rw [show s48.regs.get? GPR.t0.reg = s44.regs.get? GPR.t0.reg from read_after_other e s44 44 4 .t2 .t0 (subtotal) (by decide)]
    exact t0_44
  have a0_48 : s48.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s48.regs.get? GPR.a0.reg = s44.regs.get? GPR.a0.reg from read_after_other e s44 44 4 .t2 .a0 (subtotal) (by decide)]
    exact a0_44
  have a1_48 : s48.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s48.regs.get? GPR.a1.reg = s44.regs.get? GPR.a1.reg from read_after_other e s44 44 4 .t2 .a1 (subtotal) (by decide)]
    exact a1_44
  by_cases over48 : carry jitter smooth
  · have decision : unsignedOverflow jitter smooth := over48
    simp only [decide_eq_true decision, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    refine wide_branch h48 (site := 48) (target := 126) (budget := 23)
      (word := 0x0453e763) (imm := 78) (rhs := r 5) (lhs := r 7) (op := .BLTU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 48 126 78 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t2 (subtotal) (show (stage e s48 48 4).regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) by rw [stage_read]; exact t2_48)) (read_gpr _ .t0 (jitter) (show (stage e s48 48 4).regs.get? GPR.t0.reg = some (GPR.t0.value (jitter)) by rw [stage_read]; exact t0_48)) (taken := true) (by exact decide_eq_true ((carry_iff_wrapped_lt jitter smooth).mp over48)) (by decide) ?_
    exact finish_rejected h48 (show s48.mem = e.initial.mem from memory)
      (by simpa only [if_pos over48] using checked.symm) 21
  refine wide_branch h48 (site := 48) (target := 126) (budget := 23)
      (word := 0x0453e763) (imm := 78) (rhs := r 5) (lhs := r 7) (op := .BLTU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 48 126 78 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t2 (subtotal) (show (stage e s48 48 4).regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) by rw [stage_read]; exact t2_48)) (read_gpr _ .t0 (jitter) (show (stage e s48 48 4).regs.get? GPR.t0.reg = some (GPR.t0.value (jitter)) by rw [stage_read]; exact t0_48)) (taken := false) (by exact decide_eq_false (fun h => over48 ((carry_iff_wrapped_lt jitter smooth).mpr h))) (by decide) ?_
  let s52 := afterBranch e s48 48 126 false
  change Remaining e s52 23 _
  have h52 : Ready e s52 52 := ready_branch h48 126 false
  have a0_52 : s52.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s52.regs.get? GPR.a0.reg = s48.regs.get? GPR.a0.reg from read_after_branch e s48 48 126 false .a0]
    exact a0_48
  have a1_52 : s52.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s52.regs.get? GPR.a1.reg = s48.regs.get? GPR.a1.reg from read_after_branch e s48 48 126 false .a1]
    exact a1_48
  have t2_52 : s52.regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) := by
    rw [show s52.regs.get? GPR.t2.reg = s48.regs.get? GPR.t2.reg from read_after_branch e s48 48 126 false .t2]
    exact t2_48
  rw [if_neg over48] at checked
  have decision48 : ¬ unsignedOverflow jitter smooth := over48
  simp only [decide_eq_false decision48, Bool.not_false, if_true, List.cons_append, List.nil_append]
  refine short_put h52 (word := 0x6305) (op := .C_LUI (1,r 6)) (by simp [instructions])
    (by decide) (by decide) (pure_event h52 (by decide)) .t1 (4096)
    (execute_lui _ .t1) ?_
  let s54 := afterPut e s52 52 2 .t1 (4096)
  change Remaining e s54 22 _
  have h54 : Ready e s54 54 := ready_after_put h52 2 .t1 (by decide) (4096)
  have t1_54 : s54.regs.get? GPR.t1.reg = some (GPR.t1.value (4096)) :=
    read_after_same e s52 52 2 .t1 (4096)
  have a0_54 : s54.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s54.regs.get? GPR.a0.reg = s52.regs.get? GPR.a0.reg from read_after_other e s52 52 2 .t1 .a0 (4096) (by decide)]
    exact a0_52
  have a1_54 : s54.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s54.regs.get? GPR.a1.reg = s52.regs.get? GPR.a1.reg from read_after_other e s52 52 2 .t1 .a1 (4096) (by decide)]
    exact a1_52
  have t2_54 : s54.regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) := by
    rw [show s54.regs.get? GPR.t2.reg = s52.regs.get? GPR.t2.reg from read_after_other e s52 52 2 .t1 .t2 (4096) (by decide)]
    exact t2_52
  refine wide_put h54 (word := 0x83030313) (op := .ITYPE (0x830,r 6,r 6,.ADDI)) (by simp [instructions])
    (by decide) (by decide) (pure_event h54 (by decide)) .t1 (0x830)
    (addi_value (dst := .t1) 0x830 (4096) (0x830) (show (stage e s54 54 4).regs.get? GPR.t1.reg = some (GPR.t1.value (4096)) by rw [stage_read]; exact t1_54) (by decide)) ?_
  let s58 := afterPut e s54 54 4 .t1 (0x830)
  change Remaining e s58 21 _
  have h58 : Ready e s58 58 := ready_after_put h54 4 .t1 (by decide) (0x830)
  have t1_58 : s58.regs.get? GPR.t1.reg = some (GPR.t1.value (0x830)) :=
    read_after_same e s54 54 4 .t1 (0x830)
  have a0_58 : s58.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s58.regs.get? GPR.a0.reg = s54.regs.get? GPR.a0.reg from read_after_other e s54 54 4 .t1 .a0 (0x830) (by decide)]
    exact a0_54
  have a1_58 : s58.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s58.regs.get? GPR.a1.reg = s54.regs.get? GPR.a1.reg from read_after_other e s54 54 4 .t1 .a1 (0x830) (by decide)]
    exact a1_54
  have t2_58 : s58.regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) := by
    rw [show s58.regs.get? GPR.t2.reg = s54.regs.get? GPR.t2.reg from read_after_other e s54 54 4 .t1 .t2 (0x830) (by decide)]
    exact t2_54
  refine short_put h58 (word := 0x932a) (op := .C_ADD (r 6,r 10)) (by simp [instructions])
    (by decide) (by decide) (pure_event h58 (by decide)) .t1 (e.conn+0x830)
    (add_value (dst := .t1) (0x830) (e.conn) (e.conn+0x830) (show (stage e s58 58 2).regs.get? GPR.t1.reg = some (GPR.t1.value (0x830)) by rw [stage_read]; exact t1_58) (show (stage e s58 58 2).regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) by rw [stage_read]; exact a0_58) (BitVec.add_comm _ _)) ?_
  let s60 := afterPut e s58 58 2 .t1 (e.conn+0x830)
  change Remaining e s60 20 _
  have h60 : Ready e s60 60 := ready_after_put h58 2 .t1 (by decide) (e.conn+0x830)
  have t1_60 : s60.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x830)) :=
    read_after_same e s58 58 2 .t1 (e.conn+0x830)
  have a0_60 : s60.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s60.regs.get? GPR.a0.reg = s58.regs.get? GPR.a0.reg from read_after_other e s58 58 2 .t1 .a0 (e.conn+0x830) (by decide)]
    exact a0_58
  have a1_60 : s60.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s60.regs.get? GPR.a1.reg = s58.regs.get? GPR.a1.reg from read_after_other e s58 58 2 .t1 .a1 (e.conn+0x830) (by decide)]
    exact a1_58
  have t2_60 : s60.regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) := by
    rw [show s60.regs.get? GPR.t2.reg = s58.regs.get? GPR.t2.reg from read_after_other e s58 58 2 .t1 .t2 (e.conn+0x830) (by decide)]
    exact t2_58
  refine wide_put h60 (word := 0x00033303) (op := .LOAD (0,r 6,r 6,false,8)) (by simp [instructions])
    (by decide) (by decide) (read_mem_event h60 (by simp) t1_60) .t1 (delay)
    (mapped_load h60 .t1 .t1 0 (e.conn+0x830) (e.conn + 0x830) t1_60 (BitVec.add_zero _) (by simp [ReadField]) (alignedOffset e.conn 0x830 e.stateExtent.1 (by decide))) ?_
  let s64 := afterPut e s60 60 4 .t1 (delay)
  change Remaining e s64 19 _
  have h64 : Ready e s64 64 := ready_after_put h60 4 .t1 (by decide) (delay)
  have t1_64 : s64.regs.get? GPR.t1.reg = some (GPR.t1.value (delay)) :=
    read_after_same e s60 60 4 .t1 (delay)
  have a0_64 : s64.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s64.regs.get? GPR.a0.reg = s60.regs.get? GPR.a0.reg from read_after_other e s60 60 4 .t1 .a0 (delay) (by decide)]
    exact a0_60
  have a1_64 : s64.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s64.regs.get? GPR.a1.reg = s60.regs.get? GPR.a1.reg from read_after_other e s60 60 4 .t1 .a1 (delay) (by decide)]
    exact a1_60
  have t2_64 : s64.regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) := by
    rw [show s64.regs.get? GPR.t2.reg = s60.regs.get? GPR.t2.reg from read_after_other e s60 60 4 .t1 .t2 (delay) (by decide)]
    exact t2_60
  refine wide_put h64 (word := 0x006382b3) (op := .RTYPE (r 6,r 7,r 5,.ADD)) (by simp [instructions])
    (by decide) (by decide) (pure_event h64 (by decide)) .t0 (pto)
    (add_value (dst := .t0) (subtotal) (delay) (pto) (show (stage e s64 64 4).regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) by rw [stage_read]; exact t2_64) (show (stage e s64 64 4).regs.get? GPR.t1.reg = some (GPR.t1.value (delay)) by rw [stage_read]; exact t1_64) (rfl)) ?_
  let s68 := afterPut e s64 64 4 .t0 (pto)
  change Remaining e s68 18 _
  have h68 : Ready e s68 68 := ready_after_put h64 4 .t0 (by decide) (pto)
  have t0_68 : s68.regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) :=
    read_after_same e s64 64 4 .t0 (pto)
  have a0_68 : s68.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s68.regs.get? GPR.a0.reg = s64.regs.get? GPR.a0.reg from read_after_other e s64 64 4 .t0 .a0 (pto) (by decide)]
    exact a0_64
  have a1_68 : s68.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s68.regs.get? GPR.a1.reg = s64.regs.get? GPR.a1.reg from read_after_other e s64 64 4 .t0 .a1 (pto) (by decide)]
    exact a1_64
  have t2_68 : s68.regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) := by
    rw [show s68.regs.get? GPR.t2.reg = s64.regs.get? GPR.t2.reg from read_after_other e s64 64 4 .t0 .t2 (pto) (by decide)]
    exact t2_64
  by_cases over68 : carry subtotal delay
  · have decision : unsignedOverflow subtotal delay := over68
    simp only [decide_eq_true decision, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    refine wide_branch h68 (site := 68) (target := 126) (budget := 17)
      (word := 0x0272ed63) (imm := 58) (rhs := r 7) (lhs := r 5) (op := .BLTU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 68 126 58 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t0 (pto) (show (stage e s68 68 4).regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) by rw [stage_read]; exact t0_68)) (read_gpr _ .t2 (subtotal) (show (stage e s68 68 4).regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) by rw [stage_read]; exact t2_68)) (taken := true) (by exact decide_eq_true ((carry_iff_wrapped_lt subtotal delay).mp over68)) (by decide) ?_
    exact finish_rejected h68 (show s68.mem = e.initial.mem from memory)
      (by simpa only [if_pos over68] using checked.symm) 15
  refine wide_branch h68 (site := 68) (target := 126) (budget := 17)
      (word := 0x0272ed63) (imm := 58) (rhs := r 7) (lhs := r 5) (op := .BLTU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 68 126 58 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t0 (pto) (show (stage e s68 68 4).regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) by rw [stage_read]; exact t0_68)) (read_gpr _ .t2 (subtotal) (show (stage e s68 68 4).regs.get? GPR.t2.reg = some (GPR.t2.value (subtotal)) by rw [stage_read]; exact t2_68)) (taken := false) (by exact decide_eq_false (fun h => over68 ((carry_iff_wrapped_lt subtotal delay).mpr h))) (by decide) ?_
  let s72 := afterBranch e s68 68 126 false
  change Remaining e s72 17 _
  have h72 : Ready e s72 72 := ready_branch h68 126 false
  have t0_72 : s72.regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) := by
    rw [show s72.regs.get? GPR.t0.reg = s68.regs.get? GPR.t0.reg from read_after_branch e s68 68 126 false .t0]
    exact t0_68
  have a0_72 : s72.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s72.regs.get? GPR.a0.reg = s68.regs.get? GPR.a0.reg from read_after_branch e s68 68 126 false .a0]
    exact a0_68
  have a1_72 : s72.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s72.regs.get? GPR.a1.reg = s68.regs.get? GPR.a1.reg from read_after_branch e s68 68 126 false .a1]
    exact a1_68
  rw [if_neg over68] at checked
  have decision68 : ¬ unsignedOverflow subtotal delay := over68
  simp only [decide_eq_false decision68, Bool.not_false, if_true, List.cons_append, List.nil_append]
  refine wide_put h72 (word := 0x005283b3) (op := .RTYPE (r 5,r 5,r 7,.ADD)) (by simp [instructions])
    (by decide) (by decide) (pure_event h72 (by decide)) .t2 (twice)
    (add_value (dst := .t2) (pto) (pto) (twice) (show (stage e s72 72 4).regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) by rw [stage_read]; exact t0_72) (show (stage e s72 72 4).regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) by rw [stage_read]; exact t0_72) (rfl)) ?_
  let s76 := afterPut e s72 72 4 .t2 (twice)
  change Remaining e s76 16 _
  have h76 : Ready e s76 76 := ready_after_put h72 4 .t2 (by decide) (twice)
  have t2_76 : s76.regs.get? GPR.t2.reg = some (GPR.t2.value (twice)) :=
    read_after_same e s72 72 4 .t2 (twice)
  have t0_76 : s76.regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) := by
    rw [show s76.regs.get? GPR.t0.reg = s72.regs.get? GPR.t0.reg from read_after_other e s72 72 4 .t2 .t0 (twice) (by decide)]
    exact t0_72
  have a0_76 : s76.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s76.regs.get? GPR.a0.reg = s72.regs.get? GPR.a0.reg from read_after_other e s72 72 4 .t2 .a0 (twice) (by decide)]
    exact a0_72
  have a1_76 : s76.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s76.regs.get? GPR.a1.reg = s72.regs.get? GPR.a1.reg from read_after_other e s72 72 4 .t2 .a1 (twice) (by decide)]
    exact a1_72
  by_cases over76 : carry pto pto
  · have decision : unsignedOverflow pto pto := over76
    simp only [decide_eq_true decision, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    refine wide_branch h76 (site := 76) (target := 126) (budget := 15)
      (word := 0x0253e963) (imm := 50) (rhs := r 5) (lhs := r 7) (op := .BLTU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 76 126 50 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t2 (twice) (show (stage e s76 76 4).regs.get? GPR.t2.reg = some (GPR.t2.value (twice)) by rw [stage_read]; exact t2_76)) (read_gpr _ .t0 (pto) (show (stage e s76 76 4).regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) by rw [stage_read]; exact t0_76)) (taken := true) (by exact decide_eq_true ((carry_iff_wrapped_lt pto pto).mp over76)) (by decide) ?_
    exact finish_rejected h76 (show s76.mem = e.initial.mem from memory)
      (by simpa only [if_pos over76] using checked.symm) 13
  refine wide_branch h76 (site := 76) (target := 126) (budget := 15)
      (word := 0x0253e963) (imm := 50) (rhs := r 5) (lhs := r 7) (op := .BLTU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 76 126 50 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t2 (twice) (show (stage e s76 76 4).regs.get? GPR.t2.reg = some (GPR.t2.value (twice)) by rw [stage_read]; exact t2_76)) (read_gpr _ .t0 (pto) (show (stage e s76 76 4).regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) by rw [stage_read]; exact t0_76)) (taken := false) (by exact decide_eq_false (fun h => over76 ((carry_iff_wrapped_lt pto pto).mpr h))) (by decide) ?_
  let s80 := afterBranch e s76 76 126 false
  change Remaining e s80 15 _
  have h80 : Ready e s80 80 := ready_branch h76 126 false
  have t0_80 : s80.regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) := by
    rw [show s80.regs.get? GPR.t0.reg = s76.regs.get? GPR.t0.reg from read_after_branch e s76 76 126 false .t0]
    exact t0_76
  have a0_80 : s80.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s80.regs.get? GPR.a0.reg = s76.regs.get? GPR.a0.reg from read_after_branch e s76 76 126 false .a0]
    exact a0_76
  have a1_80 : s80.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s80.regs.get? GPR.a1.reg = s76.regs.get? GPR.a1.reg from read_after_branch e s76 76 126 false .a1]
    exact a1_76
  have t2_80 : s80.regs.get? GPR.t2.reg = some (GPR.t2.value (twice)) := by
    rw [show s80.regs.get? GPR.t2.reg = s76.regs.get? GPR.t2.reg from read_after_branch e s76 76 126 false .t2]
    exact t2_76
  rw [if_neg over76] at checked
  have decision76 : ¬ unsignedOverflow pto pto := over76
  simp only [decide_eq_false decision76, Bool.not_false, if_true, List.cons_append, List.nil_append]
  refine wide_put h80 (word := 0x00538333) (op := .RTYPE (r 5,r 7,r 6,.ADD)) (by simp [instructions])
    (by decide) (by decide) (pure_event h80 (by decide)) .t1 (elapsed)
    (add_value (dst := .t1) (twice) (pto) (elapsed) (show (stage e s80 80 4).regs.get? GPR.t2.reg = some (GPR.t2.value (twice)) by rw [stage_read]; exact t2_80) (show (stage e s80 80 4).regs.get? GPR.t0.reg = some (GPR.t0.value (pto)) by rw [stage_read]; exact t0_80) (rfl)) ?_
  let s84 := afterPut e s80 80 4 .t1 (elapsed)
  change Remaining e s84 14 _
  have h84 : Ready e s84 84 := ready_after_put h80 4 .t1 (by decide) (elapsed)
  have t1_84 : s84.regs.get? GPR.t1.reg = some (GPR.t1.value (elapsed)) :=
    read_after_same e s80 80 4 .t1 (elapsed)
  have a0_84 : s84.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s84.regs.get? GPR.a0.reg = s80.regs.get? GPR.a0.reg from read_after_other e s80 80 4 .t1 .a0 (elapsed) (by decide)]
    exact a0_80
  have a1_84 : s84.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s84.regs.get? GPR.a1.reg = s80.regs.get? GPR.a1.reg from read_after_other e s80 80 4 .t1 .a1 (elapsed) (by decide)]
    exact a1_80
  have t2_84 : s84.regs.get? GPR.t2.reg = some (GPR.t2.value (twice)) := by
    rw [show s84.regs.get? GPR.t2.reg = s80.regs.get? GPR.t2.reg from read_after_other e s80 80 4 .t1 .t2 (elapsed) (by decide)]
    exact t2_80
  by_cases over84 : carry twice pto
  · have decision : unsignedOverflow twice pto := over84
    simp only [decide_eq_true decision, Bool.not_true, Bool.false_eq_true, if_false, List.nil_append]
    refine wide_branch h84 (site := 84) (target := 126) (budget := 13)
      (word := 0x02736563) (imm := 42) (rhs := r 7) (lhs := r 6) (op := .BLTU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 84 126 42 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t1 (elapsed) (show (stage e s84 84 4).regs.get? GPR.t1.reg = some (GPR.t1.value (elapsed)) by rw [stage_read]; exact t1_84)) (read_gpr _ .t2 (twice) (show (stage e s84 84 4).regs.get? GPR.t2.reg = some (GPR.t2.value (twice)) by rw [stage_read]; exact t2_84)) (taken := true) (by exact decide_eq_true ((carry_iff_wrapped_lt twice pto).mp over84)) (by decide) ?_
    exact finish_rejected h84 (show s84.mem = e.initial.mem from memory)
      (by simpa only [if_pos over84] using checked.symm) 11
  refine wide_branch h84 (site := 84) (target := 126) (budget := 13)
      (word := 0x02736563) (imm := 42) (rhs := r 7) (lhs := r 6) (op := .BLTU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 84 126 42 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t1 (elapsed) (show (stage e s84 84 4).regs.get? GPR.t1.reg = some (GPR.t1.value (elapsed)) by rw [stage_read]; exact t1_84)) (read_gpr _ .t2 (twice) (show (stage e s84 84 4).regs.get? GPR.t2.reg = some (GPR.t2.value (twice)) by rw [stage_read]; exact t2_84)) (taken := false) (by exact decide_eq_false (fun h => over84 ((carry_iff_wrapped_lt twice pto).mpr h))) (by decide) ?_
  let s88 := afterBranch e s84 84 126 false
  change Remaining e s88 13 _
  have h88 : Ready e s88 88 := ready_branch h84 126 false
  have a0_88 : s88.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s88.regs.get? GPR.a0.reg = s84.regs.get? GPR.a0.reg from read_after_branch e s84 84 126 false .a0]
    exact a0_84
  have a1_88 : s88.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s88.regs.get? GPR.a1.reg = s84.regs.get? GPR.a1.reg from read_after_branch e s84 84 126 false .a1]
    exact a1_84
  have t1_88 : s88.regs.get? GPR.t1.reg = some (GPR.t1.value (elapsed)) := by
    rw [show s88.regs.get? GPR.t1.reg = s84.regs.get? GPR.t1.reg from read_after_branch e s84 84 126 false .t1]
    exact t1_84
  rw [if_neg over84] at checked
  have decision84 : ¬ unsignedOverflow twice pto := over84
  simp only [decide_eq_false decision84, Bool.not_false, if_true, List.cons_append, List.nil_append]
  refine wide_put h88 (word := 0x0005b283) (op := .LOAD (0,r 11,r 5,false,8)) (by simp [instructions])
    (by decide) (by decide) (span_mem_event h88 a1_88) .t0 (span)
    (mapped_load h88 .a1 .t0 0 (e.span) (e.span) a1_88 (BitVec.add_zero _) (by simp [ReadField]) (e.spanExtent.1)) ?_
  let s92 := afterPut e s88 88 4 .t0 (span)
  change Remaining e s92 12 _
  have h92 : Ready e s92 92 := ready_after_put h88 4 .t0 (by decide) (span)
  have t0_92 : s92.regs.get? GPR.t0.reg = some (GPR.t0.value (span)) :=
    read_after_same e s88 88 4 .t0 (span)
  have a0_92 : s92.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s92.regs.get? GPR.a0.reg = s88.regs.get? GPR.a0.reg from read_after_other e s88 88 4 .t0 .a0 (span) (by decide)]
    exact a0_88
  have t1_92 : s92.regs.get? GPR.t1.reg = some (GPR.t1.value (elapsed)) := by
    rw [show s92.regs.get? GPR.t1.reg = s88.regs.get? GPR.t1.reg from read_after_other e s88 88 4 .t0 .t1 (span) (by decide)]
    exact t1_88
  by_cases small : span.toNat ≤ elapsed.toNat
  · simp only [if_neg (show ¬ elapsed.toNat < (spanValue e).toNat from Nat.not_lt_of_ge small),
      List.nil_append]
    refine wide_branch h92 (site := 92) (target := 126) (budget := 11)
      (word := 0x02537163) (imm := 34) (rhs := r 5) (lhs := r 6) (op := .BGEU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 92 126 34 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t1 (elapsed) (show (stage e s92 92 4).regs.get? GPR.t1.reg = some (GPR.t1.value (elapsed)) by rw [stage_read]; exact t1_92)) (read_gpr _ .t0 (span) (show (stage e s92 92 4).regs.get? GPR.t0.reg = some (GPR.t0.value (span)) by rw [stage_read]; exact t0_92)) (taken := true) (by exact decide_eq_true small) (by decide) ?_
    exact finish_rejected h92 (show s92.mem = e.initial.mem from memory)
      (by rw [decide_eq_false (Nat.not_lt_of_ge small)] at checked; exact checked.symm) 9
  simp only [if_pos (show elapsed.toNat < (spanValue e).toNat from Nat.lt_of_not_ge small),
    List.cons_append]
  refine wide_branch h92 (site := 92) (target := 126) (budget := 11)
      (word := 0x02537163) (imm := 34) (rhs := r 5) (lhs := r 6) (op := .BGEU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 92 126 34 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t1 (elapsed) (show (stage e s92 92 4).regs.get? GPR.t1.reg = some (GPR.t1.value (elapsed)) by rw [stage_read]; exact t1_92)) (read_gpr _ .t0 (span) (show (stage e s92 92 4).regs.get? GPR.t0.reg = some (GPR.t0.value (span)) by rw [stage_read]; exact t0_92)) (taken := false) (by exact decide_eq_false small) (by decide) ?_
  let s96 := afterBranch e s92 92 126 false
  change Remaining e s96 11 _
  have h96 : Ready e s96 96 := ready_branch h92 126 false
  have a0_96 : s96.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s96.regs.get? GPR.a0.reg = s92.regs.get? GPR.a0.reg from read_after_branch e s92 92 126 false .a0]
    exact a0_92
  have longer : (before e).duration < (spanValue e).toNat := by
    rw [decide_eq_true (Nat.lt_of_not_ge small)] at checked
    exact decide_eq_true_eq.mp checked.symm
  refine short_put h96 (word := 0x6305) (op := .C_LUI (1,r 6)) (by simp [instructions])
    (by decide) (by decide) (pure_event h96 (by decide)) .t1 (4096)
    (execute_lui _ .t1) ?_
  let s98 := afterPut e s96 96 2 .t1 (4096)
  change Remaining e s98 10 _
  have h98 : Ready e s98 98 := ready_after_put h96 2 .t1 (by decide) (4096)
  have t1_98 : s98.regs.get? GPR.t1.reg = some (GPR.t1.value (4096)) :=
    read_after_same e s96 96 2 .t1 (4096)
  have a0_98 : s98.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s98.regs.get? GPR.a0.reg = s96.regs.get? GPR.a0.reg from read_after_other e s96 96 2 .t1 .a0 (4096) (by decide)]
    exact a0_96
  refine wide_put h98 (word := 0x8b830313) (op := .ITYPE (0x8b8,r 6,r 6,.ADDI)) (by simp [instructions])
    (by decide) (by decide) (pure_event h98 (by decide)) .t1 (0x8b8)
    (addi_value (dst := .t1) 0x8b8 (4096) (0x8b8) (show (stage e s98 98 4).regs.get? GPR.t1.reg = some (GPR.t1.value (4096)) by rw [stage_read]; exact t1_98) (by decide)) ?_
  let s102 := afterPut e s98 98 4 .t1 (0x8b8)
  change Remaining e s102 9 _
  have h102 : Ready e s102 102 := ready_after_put h98 4 .t1 (by decide) (0x8b8)
  have t1_102 : s102.regs.get? GPR.t1.reg = some (GPR.t1.value (0x8b8)) :=
    read_after_same e s98 98 4 .t1 (0x8b8)
  have a0_102 : s102.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s102.regs.get? GPR.a0.reg = s98.regs.get? GPR.a0.reg from read_after_other e s98 98 4 .t1 .a0 (0x8b8) (by decide)]
    exact a0_98
  refine short_put h102 (word := 0x932a) (op := .C_ADD (r 6,r 10)) (by simp [instructions])
    (by decide) (by decide) (pure_event h102 (by decide)) .t1 (e.conn+0x8b8)
    (add_value (dst := .t1) (0x8b8) (e.conn) (e.conn+0x8b8) (show (stage e s102 102 2).regs.get? GPR.t1.reg = some (GPR.t1.value (0x8b8)) by rw [stage_read]; exact t1_102) (show (stage e s102 102 2).regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) by rw [stage_read]; exact a0_102) (BitVec.add_comm _ _)) ?_
  let s104 := afterPut e s102 102 2 .t1 (e.conn+0x8b8)
  change Remaining e s104 8 _
  have h104 : Ready e s104 104 := ready_after_put h102 2 .t1 (by decide) (e.conn+0x8b8)
  have t1_104 : s104.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x8b8)) :=
    read_after_same e s102 102 2 .t1 (e.conn+0x8b8)
  refine wide_put h104 (word := 0x01833283) (op := .LOAD (24,r 6,r 5,false,8)) (by simp [instructions])
    (by decide) (by decide) (by
      change observeAt e.base s104 = some (relativeAddress e.base 104, some (e.conn + 0x8d0,8), none)
      rw [latest_mem_event h104 t1_104]
      change some (relativeAddress e.base 104, some (e.conn + 0x8b8#64 + 24#64,8), none) = _
      rw [BitVec.add_assoc]
      rfl) .t0 (latest)
    (mapped_load h104 .t1 .t0 24 (e.conn+0x8b8) (e.conn + 0x8d0) t1_104 (by rw [BitVec.add_assoc]; rfl) (by simp [ReadField]) (alignedOffset e.conn 0x8d0 e.stateExtent.1 (by decide))) ?_
  let s108 := afterPut e s104 104 4 .t0 (latest)
  change Remaining e s108 7 _
  have h108 : Ready e s108 108 := ready_after_put h104 4 .t0 (by decide) (latest)
  have t0_108 : s108.regs.get? GPR.t0.reg = some (GPR.t0.value (latest)) :=
    read_after_same e s104 104 4 .t0 (latest)
  have t1_108 : s108.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x8b8)) := by
    rw [show s108.regs.get? GPR.t1.reg = s104.regs.get? GPR.t1.reg from read_after_other e s104 104 4 .t0 .t1 (latest) (by decide)]
    exact t1_104
  refine short_put h108 (word := 0x6385) (op := .C_LUI (1,r 7)) (by simp [instructions])
    (by decide) (by decide) (pure_event h108 (by decide)) .t2 (4096)
    (execute_lui _ .t2) ?_
  let s110 := afterPut e s108 108 2 .t2 (4096)
  change Remaining e s110 6 _
  have h110 : Ready e s110 110 := ready_after_put h108 2 .t2 (by decide) (4096)
  have t2_110 : s110.regs.get? GPR.t2.reg = some (GPR.t2.value (4096)) :=
    read_after_same e s108 108 2 .t2 (4096)
  have t0_110 : s110.regs.get? GPR.t0.reg = some (GPR.t0.value (latest)) := by
    rw [show s110.regs.get? GPR.t0.reg = s108.regs.get? GPR.t0.reg from read_after_other e s108 108 2 .t2 .t0 (4096) (by decide)]
    exact t0_108
  have t1_110 : s110.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x8b8)) := by
    rw [show s110.regs.get? GPR.t1.reg = s108.regs.get? GPR.t1.reg from read_after_other e s108 108 2 .t2 .t1 (4096) (by decide)]
    exact t1_108
  refine wide_put h110 (word := 0x96038393) (op := .ITYPE (0x960,r 7,r 7,.ADDI)) (by simp [instructions])
    (by decide) (by decide) (pure_event h110 (by decide)) .t2 (2400)
    (addi_value (dst := .t2) 0x960 (4096) (2400) (show (stage e s110 110 4).regs.get? GPR.t2.reg = some (GPR.t2.value (4096)) by rw [stage_read]; exact t2_110) (by decide)) ?_
  let s114 := afterPut e s110 110 4 .t2 (2400)
  change Remaining e s114 5 _
  have h114 : Ready e s114 114 := ready_after_put h110 4 .t2 (by decide) (2400)
  have t2_114 : s114.regs.get? GPR.t2.reg = some (GPR.t2.value (2400)) :=
    read_after_same e s110 110 4 .t2 (2400)
  have t0_114 : s114.regs.get? GPR.t0.reg = some (GPR.t0.value (latest)) := by
    rw [show s114.regs.get? GPR.t0.reg = s110.regs.get? GPR.t0.reg from read_after_other e s110 110 4 .t2 .t0 (2400) (by decide)]
    exact t0_110
  have t1_114 : s114.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x8b8)) := by
    rw [show s114.regs.get? GPR.t1.reg = s110.regs.get? GPR.t1.reg from read_after_other e s110 110 4 .t2 .t1 (2400) (by decide)]
    exact t1_110
  have liveMem : s114.mem = e.initial.mem := memory
  refine wide_store h114 (word := 0x00733023) (imm := 0) (reg := 7) (by simp [instructions])
    (by decide) (by decide)
    (by simp only [observeAt, h114.pc, bind, Option.bind, relativeDelta, (show s114.regs.get? .x6 = some (e.conn+0x8b8) from t1_114)]; rfl)
    0x8b8 2400 (by simp [WriteField]) (by rw [BitVec.add_assoc]; rfl)
    (alignedOffset e.conn 0x8b8 e.stateExtent.1 (by decide)) t1_114 (read_gpr _ .t2 (2400) (show (stage e s114 114 4).regs.get? GPR.t2.reg = some (GPR.t2.value (2400)) by rw [stage_read]; exact t2_114)) ?_
  let s118 := afterStore e s114 114 0x8b8 2400
  change Remaining e s118 4 _
  have h118 : Ready e s118 118 := ready_after_store h114 0x8b8 2400 (by simp [WriteField])
  have t1_118 : s118.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x8b8)) := by
    rw [show s118.regs.get? GPR.t1.reg = s114.regs.get? GPR.t1.reg from read_after_store e s114 114 0x8b8 2400 .t1]
    exact t1_114
  have t0_118 : s118.regs.get? GPR.t0.reg = some (GPR.t0.value (latest)) := by
    rw [show s118.regs.get? GPR.t0.reg = s114.regs.get? GPR.t0.reg from read_after_store e s114 114 0x8b8 2400 .t0]
    exact t0_114
  refine wide_store h118 (word := 0x00033823) (imm := 16) (reg := 0) (by simp [instructions])
    (by decide) (by decide)
    (by simp only [observeAt, h118.pc, bind, Option.bind, relativeDelta, (show s118.regs.get? .x6 = some (e.conn+0x8b8) from t1_118)]; simp only [pure, BitVec.add_assoc]; rfl)
    0x8c8 0 (by simp [WriteField]) (by rw [BitVec.add_assoc]; rfl)
    (alignedOffset e.conn 0x8c8 e.stateExtent.1 (by decide)) t1_118 (by rfl) ?_
  let s122 := afterStore e s118 118 0x8c8 0
  change Remaining e s122 3 _
  have h122 : Ready e s122 122 := ready_after_store h118 0x8c8 0 (by simp [WriteField])
  have t1_122 : s122.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x8b8)) := by
    rw [show s122.regs.get? GPR.t1.reg = s118.regs.get? GPR.t1.reg from read_after_store e s118 118 0x8c8 0 .t1]
    exact t1_118
  have t0_122 : s122.regs.get? GPR.t0.reg = some (GPR.t0.value (latest)) := by
    rw [show s122.regs.get? GPR.t0.reg = s118.regs.get? GPR.t0.reg from read_after_store e s118 118 0x8c8 0 .t0]
    exact t0_118
  refine wide_store h122 (word := 0x02533023) (imm := 32) (reg := 5) (by simp [instructions])
    (by decide) (by decide)
    (by simp only [observeAt, h122.pc, bind, Option.bind, relativeDelta, (show s122.regs.get? .x6 = some (e.conn+0x8b8) from t1_122)]; simp only [pure, BitVec.add_assoc]; rfl)
    0x8d8 latest (by simp [WriteField]) (by rw [BitVec.add_assoc]; rfl)
    (alignedOffset e.conn 0x8d8 e.stateExtent.1 (by decide)) t1_122 (read_gpr _ .t0 (latest) (show (stage e s122 122 4).regs.get? GPR.t0.reg = some (GPR.t0.value (latest)) by rw [stage_read]; exact t0_122)) ?_
  let s126 := afterStore e s122 122 0x8d8 latest
  change Remaining e s126 2 _
  have h126 : Ready e s126 126 := ready_after_store h122 0x8d8 latest (by simp [WriteField])
  refine finish h126 ?_ 0
  rw [referenceMemory, if_pos longer]
  exact (mem_after_store e s122 122 0x8d8 latest).trans
    (patchMemCongr _ _ ((mem_after_store e s118 118 0x8c8 0).trans
      (patchMemCongr _ _ ((mem_after_store e s114 114 0x8b8 2400).trans
        (patchMemCongr _ _ liveMem)))))

theorem observes : ObservedExecution := by
  intro e
  suffices replay : Remaining e e.initial 39 (sites .rv (controls (before e) (spanValue e))) by
    simpa only [Remaining, observations, trace, List.length_map] using replay
  simp only [sites, controls]
  let variance := (before e).variance
  let high := variance >>> 62
  let scaled := variance <<< 2
  have checked := arithmetic (spanValue e) (before e)
  have h0 : Ready e e.initial 0 :=
    ⟨frame_refl _ _, (fun _ _ => rfl), by simpa [relativeAddress] using e.pc⟩
  let s0 := e.initial
  have a0_0 : s0.regs.get? GPR.a0.reg = some (GPR.a0.value e.conn) := e.arg0
  have a1_0 : s0.regs.get? GPR.a1.reg = some (GPR.a1.value e.span) := e.arg1
  refine short_put h0 (word := 0x6305) (op := .C_LUI (1,r 6)) (by simp [instructions])
    (by decide) (by decide) (pure_event h0 (by decide)) .t1 (4096)
    (execute_lui _ .t1) ?_
  let s2 := afterPut e s0 0 2 .t1 (4096)
  change Remaining e s2 38 _
  have h2 : Ready e s2 2 := ready_after_put h0 2 .t1 (by decide) (4096)
  have t1_2 : s2.regs.get? GPR.t1.reg = some (GPR.t1.value (4096)) :=
    read_after_same e s0 0 2 .t1 (4096)
  have a0_2 : s2.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s2.regs.get? GPR.a0.reg = s0.regs.get? GPR.a0.reg from read_after_other e s0 0 2 .t1 .a0 (4096) (by decide)]
    exact a0_0
  have a1_2 : s2.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s2.regs.get? GPR.a1.reg = s0.regs.get? GPR.a1.reg from read_after_other e s0 0 2 .t1 .a1 (4096) (by decide)]
    exact a1_0
  refine wide_put h2 (word := 0x8e830313) (op := .ITYPE (0x8e8,r 6,r 6,.ADDI)) (by simp [instructions])
    (by decide) (by decide) (pure_event h2 (by decide)) .t1 (0x8e8)
    (addi_value (dst := .t1) 0x8e8 (4096) (0x8e8) (show (stage e s2 2 4).regs.get? GPR.t1.reg = some (GPR.t1.value (4096)) by rw [stage_read]; exact t1_2) (by decide)) ?_
  let s6 := afterPut e s2 2 4 .t1 (0x8e8)
  change Remaining e s6 37 _
  have h6 : Ready e s6 6 := ready_after_put h2 4 .t1 (by decide) (0x8e8)
  have t1_6 : s6.regs.get? GPR.t1.reg = some (GPR.t1.value (0x8e8)) :=
    read_after_same e s2 2 4 .t1 (0x8e8)
  have a0_6 : s6.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s6.regs.get? GPR.a0.reg = s2.regs.get? GPR.a0.reg from read_after_other e s2 2 4 .t1 .a0 (0x8e8) (by decide)]
    exact a0_2
  have a1_6 : s6.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s6.regs.get? GPR.a1.reg = s2.regs.get? GPR.a1.reg from read_after_other e s2 2 4 .t1 .a1 (0x8e8) (by decide)]
    exact a1_2
  refine short_put h6 (word := 0x932a) (op := .C_ADD (r 6,r 10)) (by simp [instructions])
    (by decide) (by decide) (pure_event h6 (by decide)) .t1 (e.conn+0x8e8)
    (add_value (dst := .t1) (0x8e8) (e.conn) (e.conn+0x8e8) (show (stage e s6 6 2).regs.get? GPR.t1.reg = some (GPR.t1.value (0x8e8)) by rw [stage_read]; exact t1_6) (show (stage e s6 6 2).regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) by rw [stage_read]; exact a0_6) (BitVec.add_comm _ _)) ?_
  let s8 := afterPut e s6 6 2 .t1 (e.conn+0x8e8)
  change Remaining e s8 36 _
  have h8 : Ready e s8 8 := ready_after_put h6 2 .t1 (by decide) (e.conn+0x8e8)
  have t1_8 : s8.regs.get? GPR.t1.reg = some (GPR.t1.value (e.conn+0x8e8)) :=
    read_after_same e s6 6 2 .t1 (e.conn+0x8e8)
  have a0_8 : s8.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s8.regs.get? GPR.a0.reg = s6.regs.get? GPR.a0.reg from read_after_other e s6 6 2 .t1 .a0 (e.conn+0x8e8) (by decide)]
    exact a0_6
  have a1_8 : s8.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s8.regs.get? GPR.a1.reg = s6.regs.get? GPR.a1.reg from read_after_other e s6 6 2 .t1 .a1 (e.conn+0x8e8) (by decide)]
    exact a1_6
  refine wide_put h8 (word := 0x00033283) (op := .LOAD (0,r 6,r 5,false,8)) (by simp [instructions])
    (by decide) (by decide) (read_mem_event h8 (by simp) t1_8) .t0 (variance)
    (mapped_load h8 .t1 .t0 0 (e.conn+0x8e8) (e.conn + 0x8e8) t1_8 (BitVec.add_zero _) (by simp [ReadField]) (alignedOffset e.conn 0x8e8 e.stateExtent.1 (by decide))) ?_
  let s12 := afterPut e s8 8 4 .t0 (variance)
  change Remaining e s12 35 _
  have h12 : Ready e s12 12 := ready_after_put h8 4 .t0 (by decide) (variance)
  have t0_12 : s12.regs.get? GPR.t0.reg = some (GPR.t0.value (variance)) :=
    read_after_same e s8 8 4 .t0 (variance)
  have a0_12 : s12.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s12.regs.get? GPR.a0.reg = s8.regs.get? GPR.a0.reg from read_after_other e s8 8 4 .t0 .a0 (variance) (by decide)]
    exact a0_8
  have a1_12 : s12.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s12.regs.get? GPR.a1.reg = s8.regs.get? GPR.a1.reg from read_after_other e s8 8 4 .t0 .a1 (variance) (by decide)]
    exact a1_8
  refine wide_put h12 (word := 0x03e2d313) (op := .SHIFTIOP (62,r 5,r 6,.SRLI)) (by simp [instructions])
    (by decide) (by decide) (pure_event h12 (by decide)) .t1 (high)
    (execute_srli _ .t0 .t1 variance (show (stage e s12 12 4).regs.get? GPR.t0.reg = some (GPR.t0.value (variance)) by rw [stage_read]; exact t0_12)) ?_
  let s16 := afterPut e s12 12 4 .t1 (high)
  change Remaining e s16 34 _
  have h16 : Ready e s16 16 := ready_after_put h12 4 .t1 (by decide) (high)
  have t1_16 : s16.regs.get? GPR.t1.reg = some (GPR.t1.value (high)) :=
    read_after_same e s12 12 4 .t1 (high)
  have a0_16 : s16.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s16.regs.get? GPR.a0.reg = s12.regs.get? GPR.a0.reg from read_after_other e s12 12 4 .t1 .a0 (high) (by decide)]
    exact a0_12
  have a1_16 : s16.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s16.regs.get? GPR.a1.reg = s12.regs.get? GPR.a1.reg from read_after_other e s12 12 4 .t1 .a1 (high) (by decide)]
    exact a1_12
  have t0_16 : s16.regs.get? GPR.t0.reg = some (GPR.t0.value (variance)) := by
    rw [show s16.regs.get? GPR.t0.reg = s12.regs.get? GPR.t0.reg from read_after_other e s12 12 4 .t1 .t0 (high) (by decide)]
    exact t0_12
  by_cases fits : (before e).variance >>> 62 = 0
  case neg =>
    simp only [decide_eq_false fits, Bool.false_eq_true, if_false, List.nil_append]
    refine wide_branch h16 (site := 16) (target := 126) (budget := 33)
        (word := 0x06031763) (imm := 110) (rhs := r 0) (lhs := r 6) (op := .BNE) (by simp [instructions]) (by decide) (by decide)
        (branch_address e.base 16 126 110 (by decide))
        (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
        (read_gpr _ .t1 (high) (show (stage e s16 16 4).regs.get? GPR.t1.reg = some (GPR.t1.value (high)) by rw [stage_read]; exact t1_16)) (show (rX_bits (r 0)).run (stage e s16 16 4) = .ok (0 : Word) _ from rfl) (taken := true) (by simp [branchCond, (show high ≠ 0#64 from fits)]) (by decide) ?_
    exact finish_rejected h16 rfl (by
      have notFits : (before e).variance >>> 62 ≠ (0 : Word) := fits
      simpa only [exceedsChecked, if_neg notFits] using checked.symm) 31
  simp only [decide_eq_true fits, if_true, List.cons_append, List.nil_append, decide_eq_true_eq]

  refine wide_branch h16 (site := 16) (target := 126) (budget := 33)
      (word := 0x06031763) (imm := 110) (rhs := r 0) (lhs := r 6) (op := .BNE) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 16 126 110 (by decide))
      (e.codeAligned 126 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t1 (high) (show (stage e s16 16 4).regs.get? GPR.t1.reg = some (GPR.t1.value (high)) by rw [stage_read]; exact t1_16)) (show (rX_bits (r 0)).run (stage e s16 16 4) = .ok (0 : Word) _ from rfl) (taken := false) (by simp [branchCond, (show high = 0#64 from fits)]) (by decide) ?_
  let s20 := afterBranch e s16 16 126 false
  change Remaining e s20 33 _
  have h20 : Ready e s20 20 := ready_branch h16 126 false
  have a0_20 : s20.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s20.regs.get? GPR.a0.reg = s16.regs.get? GPR.a0.reg from read_after_branch e s16 16 126 false .a0]
    exact a0_16
  have a1_20 : s20.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s20.regs.get? GPR.a1.reg = s16.regs.get? GPR.a1.reg from read_after_branch e s16 16 126 false .a1]
    exact a1_16
  have t0_20 : s20.regs.get? GPR.t0.reg = some (GPR.t0.value (variance)) := by
    rw [show s20.regs.get? GPR.t0.reg = s16.regs.get? GPR.t0.reg from read_after_branch e s16 16 126 false .t0]
    exact t0_16
  refine short_put h20 (word := 0x028a) (op := .C_SLLI (2,r 5)) (by simp [instructions])
    (by decide) (by decide) (pure_event h20 (by decide)) .t0 (scaled)
    (execute_slli _ .t0 .t0 variance (show (stage e s20 20 2).regs.get? GPR.t0.reg = some (GPR.t0.value (variance)) by rw [stage_read]; exact t0_20)) ?_
  let s22 := afterPut e s20 20 2 .t0 (scaled)
  change Remaining e s22 32 _
  have h22 : Ready e s22 22 := ready_after_put h20 2 .t0 (by decide) (scaled)
  have t0_22 : s22.regs.get? GPR.t0.reg = some (GPR.t0.value (scaled)) :=
    read_after_same e s20 20 2 .t0 (scaled)
  have a0_22 : s22.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s22.regs.get? GPR.a0.reg = s20.regs.get? GPR.a0.reg from read_after_other e s20 20 2 .t0 .a0 (scaled) (by decide)]
    exact a0_20
  have a1_22 : s22.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s22.regs.get? GPR.a1.reg = s20.regs.get? GPR.a1.reg from read_after_other e s20 20 2 .t0 .a1 (scaled) (by decide)]
    exact a1_20
  refine wide_put h22 (word := 0x3e800313) (op := .ITYPE (1000,r 0,r 6,.ADDI)) (by simp [instructions])
    (by decide) (by decide) (pure_event h22 (by decide)) .t1 (1000)
    (execute_const _ .t1 1000) ?_
  let s26 := afterPut e s22 22 4 .t1 (1000)
  change Remaining e s26 31 _
  have h26 : Ready e s26 26 := ready_after_put h22 4 .t1 (by decide) (1000)
  have t1_26 : s26.regs.get? GPR.t1.reg = some (GPR.t1.value (1000)) :=
    read_after_same e s22 22 4 .t1 (1000)
  have a0_26 : s26.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s26.regs.get? GPR.a0.reg = s22.regs.get? GPR.a0.reg from read_after_other e s22 22 4 .t1 .a0 (1000) (by decide)]
    exact a0_22
  have a1_26 : s26.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s26.regs.get? GPR.a1.reg = s22.regs.get? GPR.a1.reg from read_after_other e s22 22 4 .t1 .a1 (1000) (by decide)]
    exact a1_22
  have t0_26 : s26.regs.get? GPR.t0.reg = some (GPR.t0.value (scaled)) := by
    rw [show s26.regs.get? GPR.t0.reg = s22.regs.get? GPR.t0.reg from read_after_other e s22 22 4 .t1 .t0 (1000) (by decide)]
    exact t0_22
  by_cases meets : 1000 ≤ ((before e).variance <<< 2).toNat
  · simp only [if_pos meets, List.nil_append]
    refine wide_branch h26 (site := 26) (target := 32) (budget := 30)
      (word := 0x0062f363) (imm := 6) (rhs := r 6) (lhs := r 5) (op := .BGEU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 26 32 6 (by decide))
      (e.codeAligned 32 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t0 (scaled) (show (stage e s26 26 4).regs.get? GPR.t0.reg = some (GPR.t0.value (scaled)) by rw [stage_read]; exact t0_26)) (read_gpr _ .t1 (1000) (show (stage e s26 26 4).regs.get? GPR.t1.reg = some (GPR.t1.value (1000)) by rw [stage_read]; exact t1_26)) (taken := true) (by exact decide_eq_true meets) (by decide) ?_
    let s32 := afterBranch e s26 26 32 true
    have h32 : Ready e s32 32 := ready_branch h26 32 true
    apply widen (rest e s32 h32 rfl scaled ?_ ?_ ?_ ?_) (by decide)
    · rw [show s32.regs.get? GPR.t0.reg = s26.regs.get? GPR.t0.reg from read_after_branch e s26 26 32 true .t0]
      exact t0_26
    · rw [show s32.regs.get? GPR.a0.reg = s26.regs.get? GPR.a0.reg from read_after_branch e s26 26 32 true .a0]
      exact a0_26
    · rw [show s32.regs.get? GPR.a1.reg = s26.regs.get? GPR.a1.reg from read_after_branch e s26 26 32 true .a1]
      exact a1_26
    · have fits' : (before e).variance >>> 62 = (0 : Word) := fits
      have meets' : 1000 ≤ ((before e).variance <<< 2).toNat := meets
      simpa only [exceedsChecked, if_pos fits', if_pos meets'] using checked
  simp only [if_neg meets, List.cons_append]
  refine wide_branch h26 (site := 26) (target := 32) (budget := 30)
      (word := 0x0062f363) (imm := 6) (rhs := r 6) (lhs := r 5) (op := .BGEU) (by simp [instructions]) (by decide) (by decide)
      (branch_address e.base 26 32 6 (by decide))
      (e.codeAligned 32 (by simp [offsets, instructions])) (by simp)
      (read_gpr _ .t0 (scaled) (show (stage e s26 26 4).regs.get? GPR.t0.reg = some (GPR.t0.value (scaled)) by rw [stage_read]; exact t0_26)) (read_gpr _ .t1 (1000) (show (stage e s26 26 4).regs.get? GPR.t1.reg = some (GPR.t1.value (1000)) by rw [stage_read]; exact t1_26)) (taken := false) (by exact decide_eq_false meets) (by decide) ?_
  let s30 := afterBranch e s26 26 32 false
  change Remaining e s30 30 _
  have h30 : Ready e s30 30 := ready_branch h26 32 false
  have a0_30 : s30.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s30.regs.get? GPR.a0.reg = s26.regs.get? GPR.a0.reg from read_after_branch e s26 26 32 false .a0]
    exact a0_26
  have a1_30 : s30.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s30.regs.get? GPR.a1.reg = s26.regs.get? GPR.a1.reg from read_after_branch e s26 26 32 false .a1]
    exact a1_26
  have t1_30 : s30.regs.get? GPR.t1.reg = some (GPR.t1.value (1000)) := by
    rw [show s30.regs.get? GPR.t1.reg = s26.regs.get? GPR.t1.reg from read_after_branch e s26 26 32 false .t1]
    exact t1_26
  refine short_put h30 (word := 0x829a) (op := .C_MV (r 5,r 6)) (by simp [instructions])
    (by decide) (by decide) (pure_event h30 (by decide)) .t0 (1000)
    (execute_mv _ .t1 .t0 1000 (show (stage e s30 30 2).regs.get? GPR.t1.reg = some (GPR.t1.value (1000)) by rw [stage_read]; exact t1_30)) ?_
  let s32 := afterPut e s30 30 2 .t0 (1000)
  change Remaining e s32 29 _
  have h32 : Ready e s32 32 := ready_after_put h30 2 .t0 (by decide) (1000)
  have t0_32 : s32.regs.get? GPR.t0.reg = some (GPR.t0.value (1000)) :=
    read_after_same e s30 30 2 .t0 (1000)
  have a0_32 : s32.regs.get? GPR.a0.reg = some (GPR.a0.value (e.conn)) := by
    rw [show s32.regs.get? GPR.a0.reg = s30.regs.get? GPR.a0.reg from read_after_other e s30 30 2 .t0 .a0 (1000) (by decide)]
    exact a0_30
  have a1_32 : s32.regs.get? GPR.a1.reg = some (GPR.a1.value (e.span)) := by
    rw [show s32.regs.get? GPR.a1.reg = s30.regs.get? GPR.a1.reg from read_after_other e s30 30 2 .t0 .a1 (1000) (by decide)]
    exact a1_30
  exact rest e s32 h32 rfl 1000 t0_32 a0_32 a1_32 (by
    have fits' : (before e).variance >>> 62 = (0 : Word) := fits
    have meets' : ¬ 1000 ≤ ((before e).variance <<< 2).toNat := meets
    simpa only [exceedsChecked, if_pos fits', if_neg meets'] using checked)

theorem executes : ExecutionExpected := by
  intro e
  obtain ⟨t, run, memory, abi, bound⟩ := observes e
  exact ⟨t, observations e, run, memory, abi, bound⟩

end Quic.PersistentCongestion.RISCV64

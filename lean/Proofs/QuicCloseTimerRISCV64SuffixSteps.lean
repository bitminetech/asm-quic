import Expected.QuicCloseTimerRISCV64Suffix
import Proofs.QuicCloseTimerRISCV64Prefix
import Proofs.QuicCloseTimerRISCV64Call

/-! Scalar effects use the same pinned Sail handlers as the checked PTO leaf. -/
noncomputable section
namespace Quic.CloseTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event countOffset)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → regidx := .Regidx
theorem decode28 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 28)).run s = .ok (.C_BNEZ (17, .Cregidx 2)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode30 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 30)).run s = .ok (.C_LDSP (4, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode32 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 32)).run s = .ok (.C_LDSP (2, r 11)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode34 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 36 ++ halfword 34)).run s = .ok (.LOAD (0, r 11, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode38 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 38)).run s = .ok (.C_ADD (r 5, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode40 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 42 ++ halfword 40)).run s = .ok (.BTYPE (22, r 6, r 5, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode44 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 44)).run s = .ok (.C_ADD (r 5, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode46 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 48 ++ halfword 46)).run s = .ok (.BTYPE (16, r 6, r 5, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode50 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 50)).run s = .ok (.C_ADD (r 5, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode52 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 54 ++ halfword 52)).run s = .ok (.BTYPE (10, r 6, r 5, .BLTU)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode56 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 56)).run s = .ok (.C_LI (-1, r 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode58 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 60 ++ halfword 58)).run s = .ok (.BTYPE (6, r 6, r 5, .BNE)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode62 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 62)).run s = .ok (.C_LI (-2, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode64 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 64)).run s = .ok (.C_LDSP (1, r 11)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode66 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 68 ++ halfword 66)).run s = .ok (.ITYPE (2047, r 11, r 31, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode70 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 72 ++ halfword 70)).run s = .ok (.STORE (289, r 5, r 31, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode74 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 74)).run s = .ok (.C_LI (-1, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode76 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 78 ++ halfword 76)).run s = .ok (.ITYPE (2047, r 11, r 31, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode80 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 82 ++ halfword 80)).run s = .ok (.STORE (257, r 5, r 31, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode84 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 86 ++ halfword 84)).run s = .ok (.ITYPE (2047, r 11, r 31, .ADDI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode88 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 90 ++ halfword 88)).run s = .ok (.STORE (297, r 5, r 31, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode92 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 92)).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode94 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 94)).run s = .ok (.C_LDSP (0, r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode96 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 96)).run s = .ok (.C_ADDI16SP 3) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem decode98 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 98)).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

theorem executeLoad (s t : RAMMachine) (rs rd : regidx) (imm : BitVec 12) (data : Word)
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

def branchCond (lhs rhs : Word) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

theorem executeBranch (s : RAMMachine) (pc : Address) (imm : BitVec 13) (rs1 rs2 : regidx)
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




structure StaticSite (off width : Nat) (instr : instruction) : Prop where
  member : off ∈ offsets
  code :
    (width = 2 ∧ isRVC (halfword off) = true ∧
      ∀ s : RAMMachine, (currentlyEnabled .Ext_Zca).run s = .ok true s →
        (encdec_compressed_backwards (halfword off)).run s = .ok instr s) ∨
    (width = 4 ∧ isRVC (halfword off) = false ∧ off + 4 ≤ bytes.length ∧
      ∀ s : RAMMachine, (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
        (encdec_backwards (halfword (off + 2) ++ halfword off)).run s = .ok instr s)

theorem retireAt {p : Placement} {c : Call} {s after : RAMMachine} {i width : Nat}
    {inst : instruction} {event : Event} {dst : Nat} (e : Entry p c) (frame : Frame p c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i)) (site : StaticSite i width inst)
    (obs : observe c.base s = some event)
    (effect : (execute inst).run (stage c s i width) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (relativeAddress c.base dst)) :
    Fetched c.base s [event] (put after .PC (relativeAddress c.base dst)) := by
  obtain ⟨existsSite, alternative⟩ := site
  rcases alternative with ⟨rfl, kind, decode⟩ | ⟨rfl, kind, fits, decode⟩
  · exact compressedAt p c s after e frame i dst existsSite kind inst pc
      (decode s (e.platform.cpu s frame).1) obs effect next
  · exact baseAt p c s after e frame i dst existsSite kind fits inst pc
      (decode s (e.platform.cpu s frame).2) obs effect next

def stepReg (c : Call) (s : RAMMachine) (i width : Nat) (reg : Register) (v : RegisterType reg) :=
  put (put (stage c s i width) reg v) .PC (relativeAddress c.base (i + width))

theorem stepRegFrame {p : Placement} {c : Call} {s : RAMMachine} {i width : Nat}
    {reg : Register} {v : RegisterType reg} (frame : Frame p c s) (changeReg : ¬ maintained reg) :
    Frame p c (stepReg c s i width reg v) :=
  frameReg (frameReg (frameReg frame .nextPC _ (by simp [maintained])) reg v changeReg)
    .PC _ (by simp [maintained])

theorem stepRegPC (c : Call) (s : RAMMachine) (i width : Nat) (reg : Register) (v : RegisterType reg) :
    (stepReg c s i width reg v).regs.get? .PC = some (relativeAddress c.base (i + width)) :=
  read_put _ _ _

theorem stepRegOther (c : Call) (s : RAMMachine) (i width : Nat) (reg q : Register) (v : RegisterType reg)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) (other : q ≠ reg) :
    (stepReg c s i width reg v).regs.get? q = s.regs.get? q :=
  (read_put_other _ _ _ _ notPC).trans
    ((read_put_other _ _ _ _ other).trans (read_put_other _ _ _ _ notNext))

theorem stepRegValue (c : Call) (s : RAMMachine) (i width : Nat) (reg : Register) (v : RegisterType reg)
    (notPC : reg ≠ .PC) : (stepReg c s i width reg v).regs.get? reg = some v :=
  (read_put_other _ _ _ _ notPC).trans (read_put _ _ _)

theorem retireRegAt {p : Placement} {c : Call} {s : RAMMachine} {i width : Nat}
    {inst : instruction} {event : Event} (e : Entry p c) (frame : Frame p c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i)) (site : StaticSite i width inst)
    (obs : observe c.base s = some event) (reg : Register) (v : RegisterType reg)
    (notNext : Register.nextPC ≠ reg)
    (effect : (execute inst).run (stage c s i width) = .ok (.Retire_Success ()) (put (stage c s i width) reg v)) :
    Fetched c.base s [event] (stepReg c s i width reg v) :=
  retireAt e frame pc site obs effect
    ((read_put_other _ _ _ _ notNext).trans (nextAlong c s i width))

def stepStore (p : Placement) (c : Call) (s : RAMMachine) (i width : Nat) (loc v : Word) :=
  put (patchWord (stage c s i width) (p.physical loc) v) .PC (relativeAddress c.base (i + width))

theorem stepStoreFrame {p : Placement} {c : Call} {s : RAMMachine} {i width : Nat}
    {loc v : Word} (e : Entry p c) (h : Frame p c s) (locOk : loc ∈ writeLocations c) :
    Frame p c (stepStore p c s i width loc v) :=
  frameReg (frameWord e (frameReg h .nextPC _ (by simp [maintained])) loc v locOk)
    .PC _ (by simp [maintained])

theorem stepStoreOther (p : Placement) (c : Call) (s : RAMMachine) (i width : Nat) (loc v : Word)
    (reg : Register) (notPC : reg ≠ .PC) (notNext : reg ≠ .nextPC) :
    (stepStore p c s i width loc v).regs.get? reg = s.regs.get? reg :=
  (read_put_other _ _ _ _ notPC).trans
    ((congrArg (·.get? reg) (wordRegs (stage c s i width) (p.physical loc) v)).trans
      (read_put_other _ _ _ _ notNext))

theorem retireStoreAt {p : Placement} {c : Call} {s : RAMMachine} {i width : Nat}
    {inst : instruction} {event : Event} (e : Entry p c) (frame : Frame p c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i)) (site : StaticSite i width inst)
    (obs : observe c.base s = some event) (loc v : Word)
    (effect : (execute inst).run (stage c s i width) =
      .ok (.Retire_Success ()) (patchWord (stage c s i width) (p.physical loc) v)) :
    Fetched c.base s [event] (stepStore p c s i width loc v) :=
  retireAt e frame pc site obs effect (storedNext c s i width _ _)

theorem loadMapped (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (reg : regidx) (pointer loc : Word) (imm : BitVec 12)
    (locEq : pointer + sign_extend (m := 64) imm = loc)
    (readable : loc ∈ writeLocations c ++ keptInputs c) (aligned : loc.toNat % 8 = 0)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) loc 8)) s := by
  have lease := e.platform.store s frame (slot c 4) (stackLoc c 4 (by decide))
  obtain ⟨status, atStatus, mprv⟩ := lease.mstatus
  obtain ⟨mode, modeEq⟩ := e.platform.userMode s frame
  obtain ⟨ram, unm⟩ := e.platform.read s frame loc readable
  rw [← locEq] at ram unm aligned ⊢
  exact registerWordRead reg source unm status mode atStatus mprv lease.user modeEq ram aligned

theorem site28 : StaticSite 28 2 (.C_BNEZ (17, .Cregidx 2)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode28⟩⟩

theorem site30 : StaticSite 30 2 (.C_LDSP (4, r 6)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode30⟩⟩

theorem site32 : StaticSite 32 2 (.C_LDSP (2, r 11)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode32⟩⟩

theorem site34 : StaticSite 34 4 (.LOAD (0, r 11, r 5, false, 8)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode34⟩⟩

theorem site38 : StaticSite 38 2 (.C_ADD (r 5, r 6)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode38⟩⟩

theorem site40 : StaticSite 40 4 (.BTYPE (22, r 6, r 5, .BLTU)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode40⟩⟩

theorem site44 : StaticSite 44 2 (.C_ADD (r 5, r 6)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode44⟩⟩

theorem site46 : StaticSite 46 4 (.BTYPE (16, r 6, r 5, .BLTU)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode46⟩⟩

theorem site50 : StaticSite 50 2 (.C_ADD (r 5, r 6)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode50⟩⟩

theorem site52 : StaticSite 52 4 (.BTYPE (10, r 6, r 5, .BLTU)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode52⟩⟩

theorem site56 : StaticSite 56 2 (.C_LI (-1, r 6)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode56⟩⟩

theorem site58 : StaticSite 58 4 (.BTYPE (6, r 6, r 5, .BNE)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode58⟩⟩

theorem site62 : StaticSite 62 2 (.C_LI (-2, r 5)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode62⟩⟩

theorem site64 : StaticSite 64 2 (.C_LDSP (1, r 11)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode64⟩⟩

theorem site66 : StaticSite 66 4 (.ITYPE (2047, r 11, r 31, .ADDI)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode66⟩⟩

theorem site70 : StaticSite 70 4 (.STORE (289, r 5, r 31, 8)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode70⟩⟩

theorem site74 : StaticSite 74 2 (.C_LI (-1, r 5)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode74⟩⟩

theorem site76 : StaticSite 76 4 (.ITYPE (2047, r 11, r 31, .ADDI)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode76⟩⟩

theorem site80 : StaticSite 80 4 (.STORE (257, r 5, r 31, 8)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode80⟩⟩

theorem site84 : StaticSite 84 4 (.ITYPE (2047, r 11, r 31, .ADDI)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode84⟩⟩

theorem site88 : StaticSite 88 4 (.STORE (297, r 5, r 31, 8)) :=
  ⟨by decide, Or.inr ⟨rfl, by decide, by decide, decode88⟩⟩

theorem site92 : StaticSite 92 2 (.C_LI (0, r 10)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode92⟩⟩

theorem site94 : StaticSite 94 2 (.C_LDSP (0, r 1)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode94⟩⟩

theorem site96 : StaticSite 96 2 (.C_ADDI16SP 3) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode96⟩⟩

theorem site98 : StaticSite 98 2 (.C_JR (r 1)) :=
  ⟨by decide, Or.inl ⟨rfl, by decide, decode98⟩⟩

private theorem sumEffect (s : RAMMachine) (a b : Word)
    (left : (rX_bits (r 5)).run s = .ok a s)
    (right : (rX_bits (r 6)).run s = .ok b s) :
    (execute (.C_ADD (r 5, r 6))).run s = .ok (.Retire_Success ()) (put s .x5 (a+b)) := by
  change (execute_RTYPE (r 6) (r 5) (r 5) .ADD).run s = _
  simp only [execute_RTYPE, run_bind, left, right]
  rfl

private theorem source5 (s : RAMMachine) (a : Word) (h : s.regs.get? .x5 = some a) :
    (rX_bits (r 5)).run s = .ok a s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x5 a h

private theorem source6 (s : RAMMachine) (a : Word) (h : s.regs.get? .x6 = some a) :
    (rX_bits (r 6)).run s = .ok a s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x6 a h

private theorem source10 (s : RAMMachine) (a : Word) (h : s.regs.get? .x10 = some a) :
    (rX_bits (r 10)).run s = .ok a s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x10 a h

def branchAfter (c : Call) (s : RAMMachine) (off width dst : Nat) (take : Bool) : RAMMachine :=
  if take then put (stage c s off width) .nextPC (relativeAddress c.base dst) else stage c s off width

def branchState (c : Call) (s : RAMMachine) (off width dst : Nat) (take : Bool) : RAMMachine :=
  put (branchAfter c s off width dst take) .PC (relativeAddress c.base (if take then dst else off + width))

theorem branchOther (c : Call) (s : RAMMachine) (off width dst : Nat) (take : Bool) (q : Register)
    (pc : q ≠ .PC) (next : q ≠ .nextPC) :
    (branchState c s off width dst take).regs.get? q = s.regs.get? q := by
  cases take <;> simp only [branchState, branchAfter, stage, if_true, if_false, Bool.false_eq_true,
    read_put_other _ _ _ _ pc, read_put_other _ _ _ _ next]

theorem branchMem (c : Call) (s : RAMMachine) (off width dst : Nat) (take : Bool) :
    (branchState c s off width dst take).mem = s.mem := by
  cases take <;> rfl

theorem branchFrame {p : Placement} {c : Call} {s : RAMMachine} {i width dst : Nat}
    {take : Bool} (frame : Frame p c s) : Frame p c (branchState c s i width dst take) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q h
    exact (branchOther c s i width dst take q h.1 h.2.1).trans (frame.1 q h)
  · intro j outside
    exact (congrArg (fun m : _ => m[j]?) (branchMem c s i width dst take)).trans (frame.2 j outside)
  · intro j present
    rw [branchMem]
    exact frame.retains j present

theorem branchPC (c : Call) (s : RAMMachine) (i width dst : Nat) (take : Bool) :
    (branchState c s i width dst take).regs.get? .PC = some (relativeAddress c.base (if take then dst else i + width)) :=
  read_put _ _ _

private theorem branchRun {p : Placement} {c : Call} {s : RAMMachine} {i width dst : Nat}
    {inst : instruction} (e : Entry p c) (frame : Frame p c s)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i)) (site : StaticSite i width inst)
    (obs : observe c.base s = some (plain c i))
    (imm : BitVec 13) (rst rsf : regidx) (a b : Word) (op : bop)
    (supported : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (scalar : execute inst = execute_BTYPE imm rsf rst op)
    (readA : (rX_bits rst).run (stage c s i width) = .ok a (stage c s i width))
    (readB : (rX_bits rsf).run (stage c s i width) = .ok b (stage c s i width))
    (target : relativeAddress c.base i + sign_extend (m := 64) imm = relativeAddress c.base dst)
    (even : dst % 2 = 0) (bound : dst < bytes.length) :
    Fetched c.base s [plain c i] (branchState c s i width dst (branchCond a b op)) := by
  let armed := stage c s i width
  have armedFrame : Frame p c armed := frameReg frame .nextPC _ (by simp [maintained])
  have armedPC : armed.regs.get? .PC = some (relativeAddress c.base i) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have safe : Sail.BitVec.access (relativeAddress c.base i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [target]
    exact codeEven c p e dst bound even
  have effect := executeBranch armed _ imm rst rsf a b armedPC readA readB safe
    (e.platform.cpu armed armedFrame).1 op supported
  rw [target] at effect
  have known : (branchAfter c s i width dst (branchCond a b op)).regs.get? .nextPC =
      some (relativeAddress c.base (if branchCond a b op then dst else i+width)) := by
    cases branchCond a b op <;> exact read_put _ _ _
  exact retireAt e frame pc site obs (by rw [scalar]; exact effect) known

theorem branchStatus (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c) (h : Frame p c s)
    (pc : s.regs.get? .PC = some (continuation c)) (a : Word) (status : s.regs.get? .x10 = some a) :
    Fetched c.base s [plain c 28] (branchState c s 28 2 62 (a != 0)) := by
  have observed := plainAt c.base s 28 pc (by decide) (by decide)
  have src : (stage c s 28 2).regs.get? .x10 = some a := (read_put_other _ _ _ _ (by decide)).trans status
  exact branchRun e h pc site28 observed 34 (r 10) (r 0) a 0 .BNE (by simp) rfl
    (source10 _ _ src) rfl (advance c.base 28 34) (by decide) (by decide)

theorem addAndBranch (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c) (frame : Frame p c s)
    (i : Nat) (which : i = 38 ∨ i = 44 ∨ i = 50)
    (pc : s.regs.get? .PC = some (relativeAddress c.base i))
    (a b : Word) (sumReg : s.regs.get? .x5 = some a) (ptoReg : s.regs.get? .x6 = some b) :
    ∃ t, Fetched c.base s (addTrace c i) t ∧ Frame p c t ∧
      t.regs.get? .PC = some (relativeAddress c.base (if (a+b).toNat < b.toNat then 62 else i + 6)) ∧
      t.regs.get? .x5 = some (a+b) ∧ t.regs.get? .x6 = some b ∧ t.mem = s.mem ∧
      t.regs.get? .x2 = s.regs.get? .x2 := by
  let u := stepReg c s i 2 .x5 (a+b)
  let takes : Bool := decide ((a+b).toNat < b.toNat)
  let t := branchState c u (i+2) 4 62 takes
  have site : StaticSite i 2 (.C_ADD (r 5, r 6)) := by
    rcases which with rfl | rfl | rfl
    · exact site38
    · exact site44
    · exact site50
  have pureAdd := plainAt c.base s i pc (by rcases which with rfl | rfl | rfl <;> decide)
    (by rcases which with rfl | rfl | rfl <;> decide)
  have sum := source5 (stage c s i 2) a ((read_put_other _ _ _ _ (by decide)).trans sumReg)
  have period := source6 (stage c s i 2) b ((read_put_other _ _ _ _ (by decide)).trans ptoReg)
  have first : Fetched c.base s [plain c i] u :=
    retireRegAt e frame pc site pureAdd .x5 (a+b) (by decide) (sumEffect _ a b sum period)
  have uFrame : Frame p c u := stepRegFrame frame (by simp [maintained])
  have uPc : u.regs.get? .PC = some (relativeAddress c.base (i+2)) := stepRegPC _ _ _ _ _ _
  have uSum : u.regs.get? .x5 = some (a+b) := stepRegValue _ _ _ _ _ _ (by decide)
  have uPeriod : u.regs.get? .x6 = some b :=
    (stepRegOther c s i 2 .x5 .x6 (a+b) (by decide) (by decide) (by decide)).trans ptoReg
  have vSum := source5 (stage c u (i+2) 4) (a+b) ((read_put_other _ _ _ _ (by decide)).trans uSum)
  have vPeriod := source6 (stage c u (i+2) 4) b ((read_put_other _ _ _ _ (by decide)).trans uPeriod)
  let d := BitVec.ofNat 13 (60 - i)
  have siteJ : StaticSite (i+2) 4 (.BTYPE (d, r 6, r 5, .BLTU)) := by
    rcases which with rfl | rfl | rfl
    · exact site40
    · exact site46
    · exact site52
  have jumpEq : relativeAddress c.base (i+2) + sign_extend (m := 64) d = relativeAddress c.base 62 := by
    rcases which with rfl | rfl | rfl
    · exact advance c.base 40 22
    · exact advance c.base 46 16
    · exact advance c.base 52 10
  have pureBranch := plainAt c.base u (i+2) uPc (by rcases which with rfl | rfl | rfl <;> decide)
    (by rcases which with rfl | rfl | rfl <;> decide)
  have second : Fetched c.base u [plain c (i+2)] t := branchRun e uFrame uPc siteJ pureBranch
    d (r 5) (r 6) (a+b) b .BLTU (by simp) rfl vSum vPeriod jumpEq (by decide) (by decide)
  have atTarget := branchPC c u (i+2) 4 62 takes
  have sp := stepRegOther c s i 2 .x5 .x2 (a+b) (by decide) (by decide) (by decide)
  exact ⟨t, join first second, branchFrame uFrame, by simpa only [takes, decide_eq_true_eq, Nat.add_assoc] using atTarget,
    (branchOther c u (i+2) 4 62 takes .x5 (by decide) (by decide)).trans uSum,
    (branchOther c u (i+2) 4 62 takes .x6 (by decide) (by decide)).trans uPeriod,
    branchMem c u (i+2) 4 62 takes,
    (branchOther c u (i+2) 4 62 takes .x2 (by decide) (by decide)).trans sp⟩


theorem capDeadline (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 62)) :
    ∃ t, Fetched c.base s [plain c 62] t ∧ Frame p c t ∧
      t.regs.get? .PC = some (relativeAddress c.base 64) ∧ t.regs.get? .x5 = some (-2 : Word) ∧
      t.mem = s.mem ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  have evt := plainAt c.base s 62 pc (by decide) (by decide)
  let t := stepReg c s 62 2 .x5 (-2)
  have instruction : (execute (.C_LI (-2, r 5))).run (stage c s 62 2) =
      .ok (.Retire_Success ()) (put (stage c s 62 2) .x5 (-2)) :=
    add_immediate (-2) (r 0) (r 5) 0 rfl rfl
  have run : Fetched c.base s [plain c 62] t :=
    retireRegAt e frame pc site62 evt .x5 (-2) (by decide) instruction
  exact ⟨t, run, stepRegFrame frame (by simp [maintained]), read_put _ _ _,
    stepRegValue _ _ _ _ _ _ (by decide), rfl,
    stepRegOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)⟩

theorem finiteDeadline (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (pc : s.regs.get? .PC = some (relativeAddress c.base 56))
    (a : Word) (value : s.regs.get? .x5 = some a) :
    ∃ t, Fetched c.base s ([plain c 56, plain c 58] ++ (if a = -1 then [plain c 62] else [])) t ∧
      Frame p c t ∧ t.regs.get? .PC = some (relativeAddress c.base 64) ∧
      t.regs.get? .x5 = some (if a = -1 then -2 else a) ∧
      t.mem = s.mem ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let u := stepReg c s 56 2 .x6 (-1)
  let t := branchState c u 58 4 64 (a != (-1 : Word))
  have event := plainAt c.base s 56 pc (by decide) (by decide)
  have instruction : (execute (.C_LI (-1, r 6))).run (stage c s 56 2) =
      .ok (.Retire_Success ()) (put (stage c s 56 2) .x6 (-1)) :=
    add_immediate (-1) (r 0) (r 6) 0 rfl rfl
  have first : Fetched c.base s [plain c 56] u :=
    retireRegAt e frame pc site56 event .x6 (-1) (by decide) instruction
  have uFrame : Frame p c u := stepRegFrame frame (by simp [maintained])
  have uPc : u.regs.get? .PC = some (relativeAddress c.base 58) := read_put _ _ _
  have uSum : u.regs.get? .x5 = some a :=
    (stepRegOther c s 56 2 .x6 .x5 (-1) (by decide) (by decide) (by decide)).trans value
  have uConst : u.regs.get? .x6 = some (-1 : Word) := stepRegValue _ _ _ _ _ _ (by decide)
  have sum := source5 (stage c u 58 4) a ((read_put_other _ _ _ _ (by decide)).trans uSum)
  have limit := source6 (stage c u 58 4) (-1) ((read_put_other _ _ _ _ (by decide)).trans uConst)
  have branchEvent := plainAt c.base u 58 uPc (by decide) (by decide)
  have second : Fetched c.base u [plain c 58] t := branchRun e uFrame uPc site58 branchEvent
    6 (r 5) (r 6) a (-1) .BNE (by simp) rfl sum limit (advance c.base 58 6) (by decide) (by decide)
  have tFrame : Frame p c t := branchFrame uFrame
  have tPc := branchPC c u 58 4 64 (a != (-1 : Word))
  have tValue := (branchOther c u 58 4 64 (a != (-1 : Word)) .x5 (by decide) (by decide)).trans uSum
  have tMem : t.mem = s.mem := branchMem c u 58 4 64 _
  have uSp := stepRegOther c s 56 2 .x6 .x2 (-1) (by decide) (by decide) (by decide)
  have tSp : t.regs.get? .x2 = s.regs.get? .x2 :=
    (branchOther c u 58 4 64 (a != (-1 : Word)) .x2 (by decide) (by decide)).trans uSp
  by_cases same : a = -1
  · have near : t.regs.get? .PC = some (relativeAddress c.base 62) := by
      simpa only [t, same, bne_self_eq_false, Bool.false_eq_true, if_false] using tPc
    obtain ⟨ret, last, fr, pcRet, val, m, sp⟩ := capDeadline p c t e tFrame near
    exact ⟨ret, by simpa only [if_pos same] using join first (join second last), fr, pcRet,
      by simpa only [if_pos same] using val, m.trans tMem, sp.trans tSp⟩
  · have far : t.regs.get? .PC = some (relativeAddress c.base 64) := by
      have h : (a != (-1 : Word)) = true := bne_iff_ne.mpr same
      simpa only [t, h, if_true] using tPc
    exact ⟨t, by simpa only [if_neg same] using join first second, tFrame, far,
      by simpa only [if_neg same] using tValue, tMem, tSp⟩

end Quic.CloseTimer.RISCV64

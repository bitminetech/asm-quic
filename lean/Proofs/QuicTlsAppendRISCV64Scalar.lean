import Proofs.QuicTlsAppendRISCV64Decode

noncomputable section
namespace Quic.TlsAppend.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

inductive G where
  | t0 | t1 | t2 | a0 | a1 | a2 | a3 | a4 | a5
  deriving DecidableEq

def G.reg : G → Register
  | .t0 => .x5 | .t1 => .x6 | .t2 => .x7
  | .a0 => .x10 | .a1 => .x11 | .a2 => .x12 | .a3 => .x13 | .a4 => .x14 | .a5 => .x15

def G.index : G → BitVec 5
  | .t0 => 5 | .t1 => 6 | .t2 => 7
  | .a0 => 10 | .a1 => 11 | .a2 => 12 | .a3 => 13 | .a4 => 14 | .a5 => 15

theorem G.width (g : G) : RegisterType g.reg = Word := by cases g <;> rfl

def G.get (g : G) (s : RAMMachine) : Word :=
  ((s.regs.get? g.reg).map (cast g.width)).getD 0

def G.set (g : G) (s : RAMMachine) (v : Word) : RAMMachine := put s g.reg (cast g.width.symm v)

def Complete (s : RAMMachine) : Prop := ∀ g : G, (s.regs.get? g.reg).isSome

theorem G.read (g : G) (s : RAMMachine) (present : Complete s) :
    (rX_bits (.Regidx g.index)).run s = .ok (g.get s) s := by
  have h := present g
  have avail : s.regs.get? g.reg = some (cast g.width.symm (g.get s)) := by
    unfold G.get
    cases eq : s.regs.get? g.reg with
    | none => simp [eq] at h
    | some v => simp
  have read := run_read s g.reg _ avail
  cases g <;>
    simp [G.reg, G.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] at read ⊢ <;>
    rw [read] <;> rfl

theorem G.write (g : G) (s : RAMMachine) (v : Word) :
    (wX_bits (.Regidx g.index) v).run s = .ok () (g.set s v) := by cases g <;> rfl

theorem G.getSet (g : G) (s : RAMMachine) (x : Word) : g.get (g.set s x) = x := by
  simp [G.get, G.set, read_put]

theorem G.getOther (g q : G) (s : RAMMachine) (x : Word) (neq : g ≠ q) :
    g.get (q.set s x) = g.get s := by
  unfold G.get G.set
  rw [read_put_other _ _ _ _ (by cases g <;> cases q <;> simp_all [G.reg])]

theorem G.getPC (g : G) (s : RAMMachine) (pc : Word) : g.get (put s .PC pc) = g.get s := by
  unfold G.get
  rw [read_put_other _ _ _ _ (by cases g <;> decide)]

theorem G.getNextPC (g : G) (s : RAMMachine) (pc : Word) : g.get (put s .nextPC pc) = g.get s := by
  unfold G.get
  rw [read_put_other _ _ _ _ (by cases g <;> decide)]

theorem Complete.put (s : RAMMachine) (r : Register) (x : RegisterType r) (h : Complete s) :
    Complete (Quic.RISCV64.LinuxRAM.put s r x) := by
  intro g
  by_cases eq : g.reg = r
  · subst r
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ eq]
    exact h g

private theorem completeEntry {l : Load .linuxRV} {s : Guest} (h : Loaded l s) : Complete s.machine := by
  intro g
  apply h.registers
  cases g <;> decide +kernel

private theorem G.setFrame (g : G) (s : RAMMachine) (x : Word) (fp : Nat → Prop) :
    ResidentFrame fp s (g.set s x) := by
  apply resident_put
  cases g <;> simp [G.reg, ScratchRegister]

def srcIndex : Option G → regidx
  | none => .Regidx 0
  | some g => .Regidx g.index

def srcValue (s : RAMMachine) : Option G → Word
  | none => 0
  | some g => g.get s

theorem readSource (r : Option G) (s : RAMMachine) (h : Complete s) :
    (rX_bits (srcIndex r)).run s = .ok (srcValue s r) s := by
  cases r with
  | none => rfl
  | some g => exact g.read s h

structure Cursor (l : Load .linuxRV) (s : Guest) (i : Nat) where
  cpu : RAMMachine
  pc : cpu.regs.get? .PC = some (atOffset l.actualEntry i)
  complete : Complete cpu
  frame : ResidentFrame s.footprint s.machine cpu

def Cursor.stage {l : Load .linuxRV} {s : Guest} {i : Nat} (c : Cursor l s i)
    (n : Nat) : RAMMachine := put c.cpu .nextPC (atOffset l.actualEntry (i+n))

theorem Cursor.stageFrame {l : Load .linuxRV} {s : Guest} {i : Nat} (c : Cursor l s i)
    (n : Nat) : ResidentFrame s.footprint s.machine (c.stage n) :=
  resident_trans c.frame (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem Cursor.stageComplete {l : Load .linuxRV} {s : Guest} {i : Nat} (c : Cursor l s i)
    (n : Nat) : Complete (c.stage n) := c.complete.put _ _ _

def Cursor.advance {l : Load .linuxRV} {s : Guest} {i : Nat} (_ : Cursor l s i)
    (j : Nat) (after : RAMMachine) (h : Complete after)
    (frame : ResidentFrame s.footprint s.machine after) : Cursor l s j :=
  ⟨put after .PC (atOffset l.actualEntry j), read_put _ _ _, h.put _ _ _,
    resident_trans frame (resident_put _ _ _ _ (by simp [ScratchRegister]))⟩

theorem Cursor.step (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (ins : instruction) (decoded : decodedAt i = ins)
    (event : Access) (obs : (observe ins).run c.cpu = .ok event c.cpu)
    (effect : (execute ins).run (c.stage 4) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (atOffset l.actualEntry j))
    (complete : Complete after) (framed : ResidentFrame s.footprint s.machine after)
    (shape : Shell c.cpu after) :
    Segment (continuation l) c.cpu [event] (c.advance j after complete framed).cpu :=
  stepOne entry c.frame i hi c.pc ins decoded obs effect next shape

theorem observedPlain (c : Cursor l s i) (ins : instruction)
    (shape : ∀ m : RAMMachine, (observe ins).run m =
      ((do let pc ← get_arch_pc (); pure ⟨pc,4,none,none⟩ : SailM Access)).run m) :
    (observe ins).run c.cpu = .ok (plain l.actualEntry i) c.cpu := by
  have pc : (get_arch_pc ()).run c.cpu = .ok (atOffset l.actualEntry i) c.cpu := run_read _ _ _ c.pc
  rw [shape]
  simp [plain, run_bind, Quic.RISCV64.LinuxRAM.run_map, pc, run_pure]

private theorem executeAddi (a : BitVec 12) (r : Option G) (d : G)
    (cpu : RAMMachine) (h : Complete cpu) :
    (execute_ITYPE a (srcIndex r) (.Regidx d.index) .ADDI).run cpu =
      .ok (.Retire_Success ()) (d.set cpu (srcValue cpu r + sign_extend a)) := by
  simp [execute_ITYPE, Quic.RISCV64.LinuxRAM.run_map, readSource _ _ h, G.write,
    RETIRE_SUCCESS] <;> rfl

def Cursor.writeStage {l : Load .linuxRV} {s : Guest} {i : Nat} (c : Cursor l s i)
    (n : Nat) (d : G) (v : Word) : Cursor l s (i+n) :=
  c.advance (i+n) (d.set (c.stage n) v)
    ((c.stageComplete n).put _ _ _) (resident_trans (c.stageFrame n) (d.setFrame _ _ _))

theorem Cursor.writeStep (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (ins : instruction) (d : G) (v : Word) (decoded : decodedAt i = ins)
    (event : Access) (obs : (observe ins).run c.cpu = .ok event c.cpu)
    (effect : (execute ins).run (c.stage 4) = .ok (.Retire_Success ()) (d.set (c.stage 4) v)) :
    Segment (continuation l) c.cpu [event] (c.writeStage 4 d v).cpu := by
  apply c.step entry hi ins decoded event obs effect
  unfold G.set Cursor.stage
  · rw [read_put_other _ _ _ _ (by cases d <;> decide), read_put]
  · rfl

theorem Cursor.addi (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (a : BitVec 12) (src : Option G) (dst : G)
    (decoded : decodedAt i = .ITYPE (a, srcIndex src, .Regidx dst.index, .ADDI)) :
    Segment (continuation l) c.cpu [plain l.actualEntry i]
      (c.writeStage 4 dst (srcValue c.cpu src + sign_extend a)).cpu := by
  apply c.writeStep entry hi _ dst _ decoded _ (observedPlain c _ (fun _ => rfl))
  change (execute_ITYPE a (srcIndex src) (.Regidx dst.index) .ADDI).run (c.stage 4) = _
  rw [executeAddi a src dst _ (c.stageComplete 4)]
  congr 3
  cases src with
  | none => rfl
  | some g => exact g.getNextPC _ _

theorem Cursor.lui (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (imm : BitVec 20) (dst : G)
    (decoded : decodedAt i = .UTYPE (imm, .Regidx dst.index, .LUI)) :
    Segment (continuation l) c.cpu [plain l.actualEntry i]
      (c.writeStage 4 dst (sign_extend (imm ++ 0#12))).cpu := by
  apply c.writeStep entry hi _ dst _ decoded _ (observedPlain c _ (fun _ => rfl))
  change (execute_UTYPE imm (.Regidx dst.index) .LUI).run (c.stage 4) = _
  simp [execute_UTYPE, run_bind, Quic.RISCV64.LinuxRAM.run_map, run_pure, G.write, RETIRE_SUCCESS]

def arithmetic (sub : Bool) (a b : Word) : Word := if sub then a - b else a + b

theorem Cursor.arith (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (sub : Bool) (lhs rhs dst : G)
    (decoded : decodedAt i = .RTYPE (.Regidx rhs.index, .Regidx lhs.index, .Regidx dst.index,
      if sub then .SUB else .ADD)) :
    Segment (continuation l) c.cpu [plain l.actualEntry i]
      (c.writeStage 4 dst (arithmetic sub (lhs.get c.cpu) (rhs.get c.cpu))).cpu := by
  let stage := c.stage 4
  have a := lhs.read stage (c.stageComplete 4)
  have b := rhs.read stage (c.stageComplete 4)
  rw [show lhs.get stage = lhs.get c.cpu from lhs.getNextPC _ _] at a
  rw [show rhs.get stage = rhs.get c.cpu from rhs.getNextPC _ _] at b
  cases sub <;> apply c.writeStep entry hi _ dst _ decoded _ (observedPlain c _ (fun _ => rfl))
  · change (execute_RTYPE (.Regidx rhs.index) (.Regidx lhs.index) (.Regidx dst.index) .ADD).run stage = _
    simp [execute_RTYPE, a, b, Quic.RISCV64.LinuxRAM.run_map, G.write, RETIRE_SUCCESS, arithmetic]
    rfl
  · change (execute_RTYPE (.Regidx rhs.index) (.Regidx lhs.index) (.Regidx dst.index) .SUB).run stage = _
    simp [execute_RTYPE, a, b, Quic.RISCV64.LinuxRAM.run_map, G.write, RETIRE_SUCCESS, arithmetic]
    rfl
def branchCond (lhs rhs : Word) : bop → Bool
  | .BGEU => decide (rhs.toNat ≤ lhs.toNat)
  | .BLTU => decide (lhs.toNat < rhs.toNat)
  | .BEQ => lhs == rhs
  | .BNE => lhs != rhs
  | _ => false

theorem executeBranch (s : RAMMachine) (pc : Baseline.Address) (imm : BitVec 13) (rs1 rs2 : regidx)
    (lhs rhs : Baseline.Address) (atPC : s.regs.get? .PC = some pc)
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





def Cursor.branchStage {l : Load .linuxRV} {s : Guest} {i : Nat} (c : Cursor l s i)
    (n j : Nat) (taken : Bool) : Cursor l s (if taken then j else i+n) :=
  match taken with
  | true => c.advance j (put (c.stage n) .nextPC (atOffset l.actualEntry j))
      ((c.stageComplete n).put _ _ _) (resident_trans (c.stageFrame n) (resident_put _ _ _ _ (by simp [ScratchRegister])))
  | false => c.advance (i+n) (c.stage n) (c.stageComplete n) (c.stageFrame n)

theorem Cursor.branch (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (j : Nat) (hj : j ∈ offsets) (imm : BitVec 13) (op : bop)
    (which : op = .BGEU ∨ op = .BLTU ∨ op = .BEQ ∨ op = .BNE)
    (lhs rhs : Option G) (taken : Bool)
    (comparison : branchCond (srcValue c.cpu lhs) (srcValue c.cpu rhs) op = taken)
    (dest : atOffset l.actualEntry i + sign_extend imm = atOffset l.actualEntry j)
    (decoded : decodedAt i = .BTYPE (imm, srcIndex rhs, srcIndex lhs, op)) :
    Segment (continuation l) c.cpu [plain l.actualEntry i] (c.branchStage 4 j taken).cpu := by
  let stage := c.stage 4
  have eq (g : Option G) : srcValue stage g = srcValue c.cpu g := by
    cases g with
    | none => rfl
    | some g => exact g.getNextPC _ _
  have atPC : stage.regs.get? .PC = some (atOffset l.actualEntry i) :=
    (read_put_other _ _ _ _ (by decide)).trans c.pc
  have aligned : Sail.BitVec.access (atOffset l.actualEntry i + sign_extend imm) 0 = 0#1 := by
    rw [dest]
    apply siteAligned entry j
    have := (offsetBound j hj).2
    omega
  have left := readSource lhs stage (c.stageComplete 4)
  have right := readSource rhs stage (c.stageComplete 4)
  rw [eq] at left right
  have effect := executeBranch stage _ imm _ _ _ _ atPC left right aligned
    (zca_of_frame (c.stageFrame 4).protectedFrame entry.misa) op which
  rw [dest, comparison] at effect
  cases taken
  · simp only [Bool.false_eq_true, if_false] at effect
    exact c.step entry hi _ decoded _ (observedPlain c _ (fun _ => rfl)) effect
      (read_put _ _ _) (c.stageComplete 4) (c.stageFrame 4) rfl
  · simp only [if_true] at effect
    exact c.step entry hi _ decoded _ (observedPlain c _ (fun _ => rfl)) effect
      (read_put _ _ _) ((c.stageComplete 4).put _ _ _)
      (resident_trans (c.stageFrame 4) (resident_put _ _ _ _ (by simp [ScratchRegister]))) rfl

theorem branchTarget (base : Word) (i j : Nat) (delta : BitVec 13)
    (h : BitVec.ofNat 64 i + sign_extend delta = BitVec.ofNat 64 j) :
    atOffset base i + sign_extend delta = atOffset base j := by
  simp only [atOffset, BitVec.add_assoc, h]

theorem Cursor.returnStep (c : Cursor l s i) (entry : Loaded l s) (hi : i ∈ offsets)
    (dec : decodedAt i = .JALR (0, r 1, r 0)) :
    let dest := continuation l
    let finish := put (c.stage 4) .nextPC dest
    let out := retired finish dest
    Steps dest c.cpu [plain l.actualEntry i] out ∧
      ResidentFrame s.footprint s.machine out := by
  intro dest finish out
  have fr := c.stageFrame 4
  have link : (c.stage 4).regs.get? .x1 = some dest :=
    (fr.regs _ (by simp [ScratchRegister])).symm.trans entry.link
  have exec := run_link_return (c.stage 4) dest (atOffset l.actualEntry (i+4))
    link (read_put _ _ _) (halfword_aligned_of_toNat _ entry.returnAligned)
    (zca_of_frame fr.protectedFrame entry.misa)
    (landing_disabled_of_frame fr.protectedFrame entry.misa entry.senvcfg entry.menvcfg entry.user)
  refine ⟨?_, resident_trans (resident_trans fr (resident_put _ _ _ _ (by simp [ScratchRegister])))
    (resident_put _ _ _ _ (by simp [ScratchRegister]))⟩
  apply Segment.appendTo (stepOne entry c.frame i hi c.pc _ dec (observedPlain c _ (fun _ => rfl))
    exec (read_put _ _ _) rfl)
  exact .returned _ (read_put _ _ _)

@[simp] theorem Cursor.writeMem (c : Cursor l s i) (n : Nat) (g : G) (v : Word) :
    (c.writeStage n g v).cpu.mem = c.cpu.mem := rfl

@[simp] theorem Cursor.branchMem (c : Cursor l s i) (n j : Nat) (taken : Bool) :
    (c.branchStage n j taken).cpu.mem = c.cpu.mem := by cases taken <;> rfl

@[simp] theorem Cursor.getWriteSelf {l : Load .linuxRV} {s : Guest} {i : Nat} (c : Cursor l s i)
    (n : Nat) (g : G) (v : Word) : g.get (c.writeStage n g v).cpu = v := by
  exact (g.getPC _ _).trans (g.getSet _ _)

@[simp] theorem Cursor.getWriteOther {l : Load .linuxRV} {s : Guest} {i : Nat} (c : Cursor l s i)
    (n : Nat) (g q : G) (neq : g ≠ q) (v : Word) :
    g.get (c.writeStage n q v).cpu = g.get c.cpu := by
  exact (g.getPC _ _).trans ((g.getOther _ _ _ neq).trans (g.getNextPC _ _))

@[simp] theorem Cursor.getBranch {l : Load .linuxRV} {s : Guest} {i : Nat} (c : Cursor l s i)
    (n j : Nat) (g : G) (taken : Bool) : g.get (c.branchStage n j taken).cpu = g.get c.cpu := by
  cases taken
  · exact (g.getPC _ _).trans (g.getNextPC _ _)
  · exact (g.getPC _ _).trans ((g.getNextPC _ _).trans (g.getNextPC _ _))

end Quic.TlsAppend.RISCV64
